#import "../lib.typ": *
#import "../notation.typ": *

== `Algebra.OrderedAbGroup.Properties`

#hypotheses[fix an ordered abelian group $G$ (@IsOrderedAbGroup)][

#lemma(<plusRLtReasoning>, agda: "_<+[_]")[
  For all $x, y, z : G$, if $x < y$, then $x + z < y + z$.
]
// TODO

#lemma(<plusLLtReasoning>, agda: "[_]+<_")[
  For all $x, y, z : G$, if $x < y$, then $z + x < z + y$.
]
// TODO

#lemma(<plusRLeReasoning>, agda: "_≤+[_]")[
  For all $x, y, z : G$, if $x <= y$, then $x + z <= y + z$.
]
// TODO

#lemma(<plusLLeReasoning>, agda: "[_]+≤_")[
  For all $x, y, z : G$, if $x <= y$, then $z + x <= z + y$.
]
// TODO

#lemma(<leNotGt>, agda: "≤→¬>")[
  For all $x, y : G$, if $x <= y$, then not $y < x$.
]
// TODO

#lemma(<notLtGe>, agda: "¬<→≥")[
  For all $x, y : G$, if not $x < y$, then $y <= x$.
]
// TODO

#lemma(<geUsingLt>, agda: "≥Using<")[
  For all $x, y : G$, if $x < y$ implies $y <= x$, then $y <= x$.
]
// TODO

#lemma(<plusMonoLLt>, agda: "+MonoL<")[
  For all $x, y, z : G$, if $x < y$, then $z + x < z + y$.
]
// TODO

#lemma(<plusMonoLt>, agda: "+Mono<")[
  For all $x, y, z, w : G$, if $x < y$ and $z < w$, then $x + z < y + w$.
]
// TODO

#lemma(<plusMonoLLe>, agda: "+MonoL≤")[
  For all $x, y, z : G$, if $x <= y$, then $z + x <= z + y$.
]
// TODO

#lemma(<plusMonoLe>, agda: "+Mono≤")[
  For all $x, y, z, w : G$, if $x <= y$ and $z <= w$, then $x + z <= y + w$.
]
// TODO

#lemma(<ltSumLeftPos>, agda: "<SumLeftPos")[
  For all $x, y : G$, if $0 < y$, then $x < x + y$.
]
// TODO

#lemma(<ltSumRightPos>, agda: "<SumRightPos")[
  For all $x, y : G$, if $0 < y$, then $x < y + x$.
]
// TODO

#lemma(<leSumLeftNonNeg>, agda: "≤SumLeftNonNeg")[
  For all $x, y : G$, if $0 <= y$, then $x <= x + y$.
]
// TODO

#lemma(<leSumRightNonNeg>, agda: "≤SumRightNonNeg")[
  For all $x, y : G$, if $0 <= y$, then $x <= y + x$.
]
// TODO

#lemma(<posPlusClosed>, agda: "0<+Closed")[
  For all $x, y : G$, if $0 < x$ and $0 < y$, then $0 < x + y$.
]
// TODO

#lemma(<nonNegPlusClosed>, agda: "0≤+Closed")[
  For all $x, y : G$, if $0 <= x$ and $0 <= y$, then $0 <= x + y$.
]
// TODO
]

#definition(<apart>, agda: "_#_")[
  For all ordered abelian groups $G$, two elements $x, y : G$ are *apart*, written $x apart y$, if $x < y$ or $y < x$.
]

#hypotheses[let $G$ be an ordered abelian group][

#lemma(<isTightApart>, agda: "isTight#")[
  Apartness is tight. That is, for all $x, y : G$, if not $x apart y$, then $x = y$.
]
// TODO

#lemma(<eqNotApart>, agda: "≡→¬#")[
  For all $x, y : G$, if $x = y$, then not $x apart y$.
]
// TODO

#lemma(<isSeparated>, agda: "isSeparated")[
  For all $x, y : G$, if $not not (x = y)$, then $x = y$.
]
// TODO

#lemma(<plusEquivR>, agda: "+PseudolatticeEquivR")[
  For every $z : G$, the map $x |-> x + z colon G -> G$, which translates by $z$, is an order automorphism (@IsPseudolatticeEquiv).
]
#proof[
  We show that $x |-> x + z$ has an inverse, is monotone, and reflects order. Its inverse is $x |-> x - z$, because $G$ is an abelian group under addition, and hence
  $
    (x + z) - z = x = (x - z) + z
  $
  for all $x : G$. We can view the statement that $x <= y$ implies $x + z <= y + z$ for all $x, y, z$ as the statement that the map $x |-> x + z$ is monotone for all $z$, and we have this first formulation by the corresponding axiom of ordered abelian groups. The same axiom applied at $-z$ shows that the inverse is monotone too. If $x + z <= y + z$, then
  $
    x = (x + z) - z <= (y + z) - z = y,
  $
  and thus $x |-> x + z$ reflects order.
  // TODO: Should we pull this argument into a small lemma that says to show order reflection, it suffices to show monotonicity of the inverse?
]

#corollary(<meetTranslate>, agda: "+DistL⊓")[
  For all $x, y, z : G$, $(x inter.sq y) + z = (x + z) inter.sq (y + z)$.
]
#proof[
  By @plusEquivR, $x |-> x + z$ is an order isomorphism, so it preserves meets by @presMeet.
]

#corollary(<joinTranslate>, agda: "+DistL⊔")[
  For all $x, y, z : G$, $(x union.sq y) + z = (x + z) union.sq (y + z)$.
]
#proof[
  By @plusEquivR, $x |-> x + z$ is an order isomorphism, so it preserves joins by @presJoin.
]

#lemma(<plusCancelRLe>, agda: "+CancelR≤")[
  Addition on the right reflects order. For all $x, y, z : G$, if $x + z <= y + z$, then $x <= y$.
]
#proof[
  Adding $-z$ on the right (@IsOrderedAbGroup) gives $(x + z) - z <= (y + z) - z$. By the abelian group laws, $(x + z) - z = x$ and $(y + z) - z = y$, and so $x <= y$.
]

#lemma(<plusCancelRLt>, agda: "+CancelR<")[
  Addition on the right reflects strict order. For all $x, y, z : G$, if $x + z < y + z$, then $x < y$.
]
#proof[
  The same proof as @plusCancelRLe, but with strict monotonicity of addition (@IsOrderedAbGroup) in place of non-strict monotonicity.
]

#lemma(<negFlipLe>, agda: "-Flip≤")[
  For all $x, y : G$, if $x <= y$, then $-y <= -x$.
]
#proof[
  Adding $-x - y$ on the right gives $x + (-x - y) <= y + (-x - y)$. By the abelian group laws, $x + (-x - y) = -y$ and $y + (-x - y) = -x$, and so $-y <= -x$.
]

#lemma(<negFlipLt>, agda: "-Flip<")[
  For all $x, y : G$, if $x < y$, then $-y < -x$.
]
#proof[
  As in the proof of @negFlipLe, with strict monotonicity of addition (@IsOrderedAbGroup) in place of monotonicity.
]

#lemma(<posNegNeg>, agda: "0<→-<0")[
  For all $x : G$, if $0 < x$, then $-x < 0$.
]
// TODO

#lemma(<negNegPos>, agda: "<0→0<-")[
  For all $x : G$, if $x < 0$, then $0 < -x$.
]
// TODO

#lemma(<nonNegNegNonPos>, agda: "0≤→-≤0")[
  For all $x : G$, if $0 <= x$, then $-x <= 0$.
]
// TODO

#lemma(<nonPosNegNonNeg>, agda: "≤0→0≤-")[
  For all $x : G$, if $x <= 0$, then $0 <= -x$.
]
// TODO

#lemma(<leNonNegDelta>, agda: "≤→0≤Δ")[
  For all $x, y : G$, if $x <= y$, then $0 <= y - x$.
]
// TODO

#lemma(<nonNegDeltaLe>, agda: "0≤Δ→≤")[
  For all $x, y : G$, if $0 <= y - x$, then $x <= y$.
]
// TODO

#lemma(<ltPosDelta>, agda: "<→0<Δ")[
  For all $x, y : G$, if $x < y$, then $0 < y - x$.
]
// TODO

#lemma(<posDeltaLt>, agda: "0<Δ→<")[
  For all $x, y : G$, if $0 < y - x$, then $x < y$.
]
// TODO

#lemma(<subPosLt>, agda: "subPos<")[
  For all $x, y : G$, if $0 < y$, then $x - y < x$.
]
// TODO

#lemma(<subNonNegLe>, agda: "subNonNeg≤")[
  For all $x, y : G$, if $0 <= y$, then $x - y <= x$.
]
// TODO

#lemma(<subSwapLeL>, agda: "-swap≤L")[
  For all $x, y, z : G$, if $x - y <= z$, then $x - z <= y$.
]
// TODO

#lemma(<subSwapLtL>, agda: "-swap<L")[
  For all $x, y, z : G$, if $x - y < z$, then $x - z < y$.
]
// TODO

#lemma(<subSwapLeR>, agda: "-swap≤R")[
  For all $x, y, z : G$, if $x <= y - z$, then $z <= y - x$.
]
// TODO

#lemma(<subSwapLtR>, agda: "-swap<R")[
  For all $x, y, z : G$, if $x < y - z$, then $z < y - x$.
]
// TODO

#lemma(<negPseudolatticeEquiv>, agda: "-PseudolatticeEquiv")[
  Negation $x |-> -x$ is an order isomorphism $G -> op(G)$ from $G$ to its dual (@DualPseudolattice).
]
#proof[
  We show that negation has an inverse, is monotone, and reflects order. It is its own inverse, since $-(-x) = x$. It is monotone as a map $G -> op(G)$, because if $x <= y$, then $-y <= -x$ in $G$ (@negFlipLe), which is $-x <= -y$ in $op(G)$. Its inverse is monotone as a map $op(G) -> G$, since if $x <= y$ in $op(G)$, then $y <= x$ in $G$, and negation gives $-x <= -y$ in $G$. Monotonicity of the inverse is order reflection of the original, as in @plusEquivR.
  // TODO: See TODO above about pulling out this reflective monotone inverse argument
]

#corollary(<negMeet>, agda: "-⊓")[
  For all $x, y : G$, $-(x inter.sq y) = (-x) union.sq (-y)$.
]
#proof[
  Apply @presMeet to negation $e colon G -> op(G)$, which is an order isomorphism by @negPseudolatticeEquiv. This gives
  $
    -(x inter.sq y) = e(x inter.sq_G y) = e(x) inter.sq_(op(G)) e(y) = (-x) union.sq (-y),
  $
  because meets in $op(G)$ are joins in $G$.
]

#corollary(<negJoin>, agda: "-⊔")[
  For all $x, y : G$, $-(x union.sq y) = (-x) inter.sq (-y)$.
]
#proof[
  Apply @presJoin to negation $e colon G -> op(G)$, which is an order isomorphism by @negPseudolatticeEquiv. This gives
  $
    -(x union.sq y) = e(x union.sq_G y) = e(x) union.sq_(op(G)) e(y) = (-x) inter.sq (-y),
  $
  because joins in $op(G)$ are meets in $G$.
]
]

#definition(<abs>, agda: "abs")[
  For all abelian groups $G$, the *absolute value* of an element $z : G$ is defined as
  $
    abs(z) := z union.sq (-z).
  $
]

#hypotheses[let $G$ be an ordered abelian group][

#lemma(<leAbs>, agda: "≤abs")[
  For all $z : G$, $z <= abs(z)$.
]
#proof[
  This is just the claim that $z$ is below its join with $-z$.
]

#corollary(<absLtLt>, agda: "abs<→<")[
  For all $x, y : G$, if $abs(x) < y$, then $x < y$.
]
#proof[
  We have $x <= abs(x) < y$ (@leAbs).
]

#lemma(<negLeAbs>, agda: "-≤abs")[
  For all $z : G$, $-z <= abs(z)$.
]
#proof[
  This is just the claim that $-z$ is below its join with $z$.
]

#corollary(<absLtNegLt>, agda: "abs<→>-")[
  For all $x, y : G$, if $abs(x) < y$, then $-y < x$.
]
#proof[
  We have $-x <= abs(x) < y$ (@negLeAbs), which gives $-x < y$, and then @negFlipLt gives $-y < -(-x) = x$.
]

#lemma(<absNonNeg>, agda: "0≤abs")[
  For all $z : G$, $0 <= abs(z)$.
]
#proof[
  By @IsOrderedAbGroup, $0 <= abs(z)$ if and only if not $abs(z) < 0$, so suppose $abs(z) < 0$. Then $-0 < -abs(z)$ by @negFlipLt, $-abs(z) <= -z$ by @negFlipLe applied to @leAbs, and $-z <= abs(z)$ by @negLeAbs. Since $-0 = 0$, this gives
  $
    0 < -abs(z) <= -z <= abs(z) < 0,
  $
  contradicting irreflexivity.
]

#lemma(<absNeg>, agda: "abs-")[
  For all $x : G$, $abs(-x) = abs(x)$.
]
#proof[
  We compute
  $
    abs(-x) = (-x) union.sq (-(-x)) = (-x) union.sq x = x union.sq (-x) = abs(x).
  $
  This uses $-(-x) = x$ and the commutativity of $union.sq$.
]

#lemma(<absSubComm>, agda: "abs-Comm")[
  For all $x, y : G$, $abs(x - y) = abs(y - x)$.
]
#proof[
  We compute
  $
    abs(x - y) = abs(--(x - y)) = abs(-(x - y)) = abs(y - x).
  $
  This uses that negation is its own inverse, @absNeg, and the group laws.

  // TODO: Copy editing
]

#lemma(<absDeltaLtLtPlus>, agda: "absΔ<→<+")[
  For all $x, y, z : G$, if $abs(x - y) < z$, then $y < x + z$.
]
#proof[
  Since $-(x - y) <= abs(x - y)$, we have
  $
    y = x + (-(x - y)) <= x + abs(x - y) < x + z.
  $
]

#lemma(<deltaMeetRLeAbsDelta>, agda: "Δ⊓R≤∣Δ∣")[
  For all $a, b, z : G$,
  $
    (a inter.sq z) - (b inter.sq z) <= abs(a - b).
  $
]
// TODO

#lemma(<absDeltaMeetR>, agda: "∣Δ⊓R∣≤∣Δ∣")[
  For all $x, y, z : G$,
  $
    abs(x inter.sq z - y inter.sq z) <= abs(x - y).
  $
]
#proof[
  Let $d := abs(x - y)$. We have $x - d <= y$ because $x - y <= d$, and $z - d <= z$ because $0 <= d$ (@absNonNeg). Then
  $
    (x inter.sq z) - d = (x - d) inter.sq (z - d) <= y inter.sq z
  $
  by @meetTranslate and @meetMono. Rearranging, this is $(x inter.sq z) - (y inter.sq z) <= d$. The same argument with $x$ and $y$ exchanged gives $(y inter.sq z) - (x inter.sq z) <= abs(y - x) = d$ (@absSubComm). So $d$ is an upper bound of both $(x inter.sq z) - (y inter.sq z)$ and its negation, and therefore $d$ is an upper bound of their join, which is $abs((x inter.sq z) - (y inter.sq z))$. In other words,
  $
    abs((x inter.sq z) - (y inter.sq z)) <= d = abs(x - y).
  $
]

#corollary(<deltaMeetLLeAbsDelta>, agda: "Δ⊓L≤∣Δ∣")[
  For all $x, y, z : G$,
  $
    (x inter.sq y) - (x inter.sq z) <= abs(y - z).
  $
]
// TODO

#corollary(<absDeltaMeetL>, agda: "∣Δ⊓L∣≤∣Δ∣")[
  For all $x, y, z : G$,
  $
    abs(x inter.sq y - x inter.sq z) <= abs(y - z).
  $
]
#proof[
  Apply @absDeltaMeetR to $y$, $z$, $x$ and commute both meets.
]

#corollary(<absDeltaJoinR>, agda: "∣Δ⊔R∣≤∣Δ∣")[
  For all $x, y, z : G$,
  $
    abs(x union.sq z - y union.sq z) <= abs(x - y).
  $
]
#proof[
  By @negJoin,
  $
    (-x) inter.sq (-z) = -(x union.sq z) "and" (-y) inter.sq (-z) = -(y union.sq z).
  $
  Also
  $
    abs(-a - (-b)) = abs(-(a - b)) = abs(a - b)$
  for all $a, b : G$ (@absNeg). So applying @absDeltaMeetR to $-x$, $-y$, and $-z$ gives
  $
    abs(-(x union.sq z) - (-(y union.sq z))) <= abs(-x - (-y)).
  $
  Simplifying yields
  $
    abs((x union.sq z) - (y union.sq z)) <= abs(x - y).
  $
]

#corollary(<deltaJoinRLeAbsDelta>, agda: "Δ⊔R≤∣Δ∣")[
  For all $x, y, z : G$,
  $
    (x union.sq z) - (y union.sq z) <= abs(x - y).
  $
]
// TODO

#corollary(<deltaJoinLLeAbsDelta>, agda: "Δ⊔L≤∣Δ∣")[
  For all $x, y, z : G$,
  $
    (x union.sq y) - (x union.sq z) <= abs(y - z).
  $
]
// TODO

#corollary(<absDeltaJoinL>, agda: "∣Δ⊔L∣≤∣Δ∣")[
  For all $x, y, z : G$,
  $
    abs(x union.sq y - x union.sq z) <= abs(y - z).
  $
]
#proof[
  Applying @absDeltaJoinR to $y$, $z$ and $x$ gives $abs(y union.sq x - z union.sq x) <= abs(y - z)$. The conclusion follows because joins commute.
]

#lemma(<nonNegAbsEqId>, agda: "0≤→abs≡id")[
  For all $x : G$, if $0 <= x$, then $abs(x) = x$.
]
#proof[
  By antisymmetry, it suffices to show $x <= abs(x)$ and $abs(x) <= x$. The first inequality is @leAbs. For the second, we have both $x <= x$ and $-x <= x$. The first follows by reflexivity and the second from $-x <= -0 = 0 <= x$ by @negFlipLe and by assumption. Therefore the join $abs(x) = x union.sq (-x)$ is below $x$.
]

#corollary(<absAbs>, agda: "absAbs")[
  For all $x : G$, $abs(abs(x)) = abs(x)$.
]
#proof[
  We have $0 <= abs(x)$ by @absNonNeg, so @nonNegAbsEqId applies to $abs(x)$.
]

#corollary(<absZero>, agda: "abs0")[
  We have $abs(0) = 0$.
]
#proof[
  We have $0 <= 0$, so @nonNegAbsEqId applies.
]

#lemma(<absLeZeroEqZero>, agda: "abs≤0→≡0")[
  For all $z : G$, if $abs(z) <= 0$, then $z = 0$.
]
// TODO

#lemma(<apartZeroPosAbs>, agda: "#→0<abs")[
  For all $z : G$, if $z apart 0$, then $0 < abs(z)$.
]
// TODO

#lemma(<nonPosAbsEqNeg>, agda: "≤0→abs≡-")[
  For all $x : G$, if $x <= 0$, then $abs(x) = -x$.
]
// TODO

#corollary(<posAbsEqId>, agda: "0<→abs≡id")[
  For all $x : G$, if $0 < x$, then $abs(x) = x$.
]
// TODO

#corollary(<negAbsEqNeg>, agda: "<0→abs≡-")[
  For all $x : G$, if $x < 0$, then $abs(x) = -x$.
]
// TODO

#lemma(<triangleLe>, agda: "triangularInequality")[
  For all $x, y : G$, $abs(x + y) <= abs(x) + abs(y)$.
]
#proof[
  To show that the join $abs(x + y) = (x + y) union.sq (-(x + y)) <= abs(x) + abs(y)$, it suffices to show that both $x + y <= abs(x) + abs(y)$ and $-(x + y) <= abs(x) + abs(y)$. First, $x + y <= abs(x) + y <= abs(x) + abs(y)$ by @leAbs and the monotonicity of addition, first on the right and then on the left. Second, we have $-(x + y) = (-x) + (-y)$ by the abelian group laws, and $(-x) + (-y) <= abs(x) + (-y) <= abs(x) + abs(y)$ from @negLeAbs.
]

// TODO: Name is bad, and why isn't it in the ordered abelian group properties?
#corollary(<triangleSubLe>, agda: "triangularInequality-")[
  For all $x, y, z : G$, $abs(x - y) <= abs(x - z) + abs(z - y)$.
]
// TODO

#lemma(<absLeIff>, agda: "abs≤≃")[
  For all $x, y : G$, $abs(x) <= y$ if and only if $x <= y$ and $-x <= y$.
]
#proof[
  By definition, $abs(x) = x union.sq (-x)$, and a join is below $y$ if and only if both of its arguments are below $y$ (@IsPseudolattice).
]

#lemma(<deltaAbsLeAbsDelta>, agda: "Δabs≤absΔ")[
  For all $a, b : G$, $abs(a) - abs(b) <= abs(a - b)$.
]
// TODO

#lemma(<absDeltaAbsLe>, agda: "absΔabs≤absΔ")[
  For all $x, y : G$, $abs(abs(x) - abs(y)) <= abs(x - y)$.
]
#proof[
  By @absLeIff, it suffices to show $abs(x) - abs(y) <= abs(x - y)$ and $-(abs(x) - abs(y)) <= abs(x - y)$. For the first, we have
  $
    abs(x) = abs((x - y) + y) <= abs(x - y) + abs(y)
  $
  by @triangleLe. Adding $-abs(y)$ on the right gives
  $
    abs(x) - abs(y) <= (abs(x - y) + abs(y)) - abs(y) = abs(x - y).
  $
  For the second, the same argument with $x$ and $y$ exchanged gives
  $
    -(abs(x) - abs(y)) = abs(y) - abs(x) <= abs(y - x) = abs(x - y).
  $
]
]
