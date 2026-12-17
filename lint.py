"""Check documentation and versioned evidence without running submitted code."""

import hashlib
import re
import sys
from pathlib import Path
from urllib.parse import unquote, urlsplit

from validate import Validator

ROOT = Path(__file__).resolve().parent


def inventory(folder: Path) -> list[str]:
    manifest = folder / "SHA256SUMS"
    if not manifest.is_file() or manifest.is_symlink():
        return ["missing regular SHA256SUMS"]
    errors = []
    expected = {}
    for number, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match or match[2] in expected:
            errors.append(f"SHA256SUMS:{number}: invalid or duplicate entry")
            continue
        expected[match[2]] = match[1]
    for path in sorted(folder.rglob("*")):
        name = path.relative_to(folder).as_posix()
        if path.is_symlink():
            errors.append(f"{name}: symlinks are not permitted")
            continue
        if path == manifest or not path.is_file() or ".lake" in path.parts:
            continue
        if name not in expected:
            errors.append(f"{name}: unlisted file")
            continue
        with path.open("rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual != expected.pop(name):
            errors.append(f"{name}: SHA-256 mismatch")
    return errors + [f"{name}: missing file" for name in sorted(expected)]


def links(root: Path, page: Path) -> list[str]:
    errors = []
    fenced = False
    for number, line in enumerate(page.read_text(encoding="utf-8").splitlines(), 1):
        if line.lstrip().startswith("```"):
            fenced = not fenced
            continue
        if fenced:
            continue
        for target in re.findall(r"\]\(([^)\s]+)\)", line):
            url = urlsplit(target)
            if url.scheme in {"https", "http", "mailto"} or target.startswith("#"):
                continue
            name = unquote(url.path)
            dest = (page.parent / name).resolve()
            if (
                url.scheme
                or url.netloc
                or Path(name).is_absolute()
                or not dest.is_relative_to(root)
                or not dest.exists()
            ):
                errors.append(
                    f"{page.relative_to(root)}:{number}: broken or nonportable link {target}"
                )
    return errors


def main() -> int:
    issues = []
    pages = [*ROOT.glob("*.md"), *(ROOT / "standards").rglob("*.md")]
    folders = sorted((ROOT / "solutions").glob("FE*/v*"))
    if not folders:
        issues.append("no solution versions found")
    for folder in folders:
        prefix = folder.relative_to(ROOT)
        if folder.is_symlink() or folder.parent.is_symlink() or not folder.is_dir():
            issues.append(f"{prefix}: expected regular version directory")
            continue
        problems = inventory(folder)
        if not problems:
            validator = Validator(folder, draft=False)
            validator.run()
            problems.extend(validator.errors)
            pages.extend(folder.rglob("*.md"))
        issues.extend(f"{prefix}: {message}" for message in problems)
    for page in sorted(pages):
        issues.extend(links(ROOT, page))
    if issues:
        print("\n".join(issues), file=sys.stderr)
        return 1
    print(f"Checked {len(folders)} submission versions and {len(pages)} Markdown files")
    return 0


if __name__ == "__main__":
    sys.exit(main())
