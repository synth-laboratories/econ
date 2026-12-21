# Can pure action recommendations preserve both cheap-talk payoffs?

A sender privately learns which of six cells in a two-by-three table is the true state. Every cell is equally likely. A receiver can name a row or a column and earns one for a correct answer. The sender earns one whenever the receiver names a column, even a wrong one. Everyone knows these incentives.

### How few words suffice?

A message is free to send. With a rich vocabulary the sender can simply name the cell. After hearing it the receiver flips a fair coin between its row and its column. Either choice is correct. Assign every unused message a default cell and the same response rule. Every possible report gives the sender the same chance of a column, so truth telling is optimal. The receiver gets one and the sender gets one-half.

Now allow only one distinct recommendation for each of the five available actions. The sender may randomize, and the receiver is free to mix. Can these five messages reproduce both payoffs?

**No.** The difficulty is preserving two different things at once. The receiver must stay perfectly accurate. The sender must have no reason to switch messages.

### Why a lottery cannot hide the sixth state

No incorrect answer can occur with positive probability. Even a small chance of a mistake in one cell would reduce the receiver’s average below one. Each message used in a given cell therefore leads only to that cell’s row or column.

Could the receiver choose a column more often after some messages than others? Every sender type wants whichever message yields a column most often. In equilibrium all used messages must give the same chance of a column. To deliver the target payoff that chance must be one-half.

So each cell requires a lottery placing half its weight on its row and half on its column. Seeing the two possible responses identifies the cell. Different cells cannot share even one of these messages. Six cells need at least six labels.

If the sender instead needs payoff zero, naming just the row works. At payoff one, naming just the column works. The obstruction comes from an interior payoff together with perfect accuracy. Allowing separate messages for pairs of actions also changes the counting argument.

[Lipnowski and Ravid, Econometrica 2020, supplement §C.2, p. 6](https://elliotlipnowski.com/wp-content/uploads/2021/03/ecta200175.pdf#page=36) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review](review/decision.md)

FE270 · Lean checked · Human review pending
