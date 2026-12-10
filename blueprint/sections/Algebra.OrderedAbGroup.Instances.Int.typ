#import "../lib.typ": *

== `Algebra.OrderedAbGroup.Instances.Int`

#theorem(<ZOrderedAbGroup>, agda: "ℤOrderedAbGroup")[
  The integers form an ordered abelian group (@IsOrderedAbGroup).
]
#proof[
  The integers are an ordered commutative ring, so @OrderedCommRingToOrderedAbGroup applies.
]
