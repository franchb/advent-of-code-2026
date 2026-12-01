// Project manuscript style. Visual reference: the LMCS sample article,
// https://lmcs.episciences.org/public/instructions.pdf (consulted 2026-12-01).

#let article(title: none, subtitle: none, short-title: none, series: none,
  abstract: none, keywords: (), body) = {
  set document(title: title, description: subtitle, keywords: keywords, date: none)
  set text(font: "New Computer Modern", size: 11.7pt, lang: "en",
    fill: luma(13%), hyphenate: true)
  set page(paper: "a4", margin: (x: 30mm, top: 25mm, bottom: 25mm),
    header: context if counter(page).get().first() > 1 {
      set text(size: 8.8pt)
      align(center, smallcaps(short-title))
    },
    numbering: "1", number-align: center,
  )
  set par(justify: true, leading: 0.69em, spacing: 0.62em, first-line-indent: 1.15em)
  set heading(numbering: "1.1")
  show heading: set text(hyphenate: false)
  show heading.where(level: 1): set align(center)
  show heading.where(level: 1): set text(size: 15pt, weight: "bold")
  show heading.where(level: 1): set block(above: 1.45em, below: 0.8em)
  show heading.where(level: 2): set text(size: 11.4pt, weight: "bold")
  show heading.where(level: 2): set block(above: 1.05em, below: 0.4em)
  show math.equation: set text(font: "New Computer Modern Math")
  show raw: set text(font: "DejaVu Sans Mono", size: 0.97em, style: "normal", hyphenate: false)
  show figure.caption: set text(size: 10pt)
  show figure.caption: set par(justify: false, first-line-indent: 0pt)
  set figure(gap: 0.55em)
  show bibliography: set text(size: 9.8pt)
  show bibliography: set par(justify: false, hanging-indent: 1.2em)

  align(center, {
    set par(justify: false, first-line-indent: 0pt)
    text(size: 9pt, tracking: 0.65pt, smallcaps(series))
    v(0.85em)
    block(width: 79%, text(size: 23pt, weight: "bold", hyphenate: false, title))
    v(0.3em)
    text(size: 13pt, style: "italic", subtitle)
  })
  v(1.05em)
  block(width: 100%, inset: (x: 1.35em), {
    set text(size: 10.4pt)
    set par(first-line-indent: 0pt, leading: 0.6em)
    [#smallcaps[Abstract.] #h(0.2em) #abstract]
    if keywords.len() > 0 {
      parbreak()
      [#emph[Key words.] #keywords.join(", ").]
    }
  })
  body
}

// One counter for formal statements; the label on the figure works with @ref.
#let statement(kind, name: none, body) = figure(
  kind: "statement", supplement: kind, numbering: "1",
  block(width: 100%, above: 0.65em, below: 0.5em, {
    set align(left)
    set par(justify: true, first-line-indent: 0pt)
    context {
      let n = counter(figure.where(kind: "statement")).display("1")
      strong([#kind #n#if name != none [ (#name)].])
    }
    h(0.35em)
    if kind == [Theorem] { emph(body) } else { body }
  }),
)

#let proof(body) = {
  emph[Proof.]
  h(0.22em)
  body
  h(1fr)
  box(h(0.3em) + $square.stroked.small$)
}

#let numbered(body) = {
  set math.equation(numbering: "(1)")
  body
}

#let listing(code) = block(width: 100%, inset: (left: 1em, y: 0.25em),
  align(left, raw(code, block: true)))
