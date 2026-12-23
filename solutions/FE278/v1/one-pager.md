# When a two-entry menu stays optimal

A monopolist sells two goods at zero cost. One buyer privately knows what each good is worth, between zero and one, and values the pair at their sum. The seller can offer lotteries as well as outright purchases. Truthful reporting must be at least as good as any other report, and every type must be willing to participate. Count each distinct allocation and payment, including the option to walk away.

Lahr, Niemeyer and Pycia show that tiny changes in a density's values can force complex menus. What if we also limit changes in how rapidly the density varies?

**No, complex menus cannot always be forced.** Start from the joint density

$$f(x,y)=45/(1+4x+4y)^3.$$

Take any admissible density whose maximum differences from this one in levels and the two first derivatives sum to less than $1/2000$. An exactly optimal menu offers the bundle at a suitable price and the option to buy nothing for zero. The buyer gets both goods when their combined value equals or exceeds the price. The price can change with the density. The two values may be dependent and the perturbation may favor one good.

**Why a comparison with lotteries is possible.** Consider how much utility a buyer gets from an arbitrary truthful menu. Every menu option has slope between zero and one in each valuation. A buyer picks the best option, so a one-cent increase in a valuation raises utility by at most one cent. In the sale region, bundle utility rises the full cent. There, the bundle’s utility advantage over a rival menu can only increase or stay constant.

Integration by parts expresses the revenue difference using that advantage on the top and right edges of the square, less a weighted interior term. The interior weight $3g+xg_x+yg_y$ equals $135/(1+4x+4y)^4$ at the center and stays positive throughout the neighborhood. Below the cutoff, bundle utility is zero while rival utility is nonnegative. Subtracting their weighted difference favors the bundle. Above it, move the weight to the edges where the utility advantage is at least as large. That makes the comparison conservative.

**The difficult part is asymmetry.** Choose a price that balances the sale region’s total weight against the two edges combined. One edge can still have more weight than it should. Reassign a small amount inside the square to restore both balances. Quantitative margins keep every upper segment of each edge favorable. The derivative bound protects those margins.

Other optimal menus may coexist. One small optimal menu per nearby density is enough to answer the question.

[Proof](manuscript.md) · [Earlier bundling results](review/prior.md) · Human review pending
