#import "blueprint/lib.typ": statements

#let blueprint-title = "Constructive Analysis in Cubical Agda"
#let authors = ("Jackson Brough", "Lorenzo Molena")
#set document(title: blueprint-title, author: authors)
#set page(paper: "us-letter", margin: 1in, numbering: "1")
#set text(font: "New Computer Modern", size: 12pt)
#show math.equation: set text(font: "New Computer Modern Math")
#show raw: set text(font: "JuliaMono")
#set par(justify: true)
#set heading(numbering: "1.1")
#show: statements

#let chapters = (
  (
    title: [Pseudolattices],
    sections: (
      "Relation.Binary.Order.Pseudolattice.Base",
      "Relation.Binary.Order.Pseudolattice.Properties",
    ),
  ),
  (
    title: [Ordered abelian groups],
    sections: (
      "Algebra.OrderedAbGroup.Base",
      "Algebra.OrderedAbGroup.Properties",
      "Algebra.OrderedAbGroup.Instances.Int",
      "Algebra.OrderedAbGroup.Instances.Rationals",
    ),
  ),
  (
    title: [Ordered commutative rings],
    sections: (
      "Algebra.OrderedCommRing.Base",
      "Algebra.OrderedCommRing.Properties",
    ),
  ),
)

#align(center)[
  #title[Blueprint]
  #text(size: 1.2em)[#blueprint-title]

  #authors.join(", ")
]

#outline(depth: 2)

#heading(numbering: none)[Notation]
#include "blueprint/sections/preface.typ"

#for chapter in chapters {
  heading(level: 1, chapter.title)
  for section in chapter.sections { include "blueprint/sections/" + section + ".typ" }
}

#bibliography("blueprint/references.bib", style: "ieee")
