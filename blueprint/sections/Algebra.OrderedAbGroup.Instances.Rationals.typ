#import "../lib.typ": *

== `Algebra.OrderedAbGroup.Instances.Rationals`

#theorem(<QOrderedAbGroup>, agda: "ℚOrderedAbGroup")[
  The rationals form an ordered abelian group (@IsOrderedAbGroup).
]
#proof[
  The rationals are an ordered commutative ring, so @OrderedCommRingToOrderedAbGroup applies.
]
