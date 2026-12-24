module

public import DCH.Merger.Machine.ScanStationSeed

/-! Stationary handles stored with the two-way archive links.
Each node stores a direct handle to the incident stationary record,
the three words of its publication port and its two links. The index
in a seed is the position of the referenced record in the tape model. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay Cslib.Algorithms.Lean
open scoped Classical

variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
variable {a b p q : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local p q}
  {nameAt : SiteEnd S V G → ℕ} {portAt_ : SiteEnd S V G → EndPort}

structure StationNode where
  seed : StationSeed
  port : EndPort
  prev : ℕ
  next : ℕ

/-- Auxiliary fields at an address obtained by a pointer read. -/
abbrev StationStore := ℕ → Option StationNode

structure StationNode.Held (h : StationStore) (addr : Old → ℕ)
    (port : Old → EndPort) (e : Old) (z : StationNode) : Prop where
  read_ : h (addr e)=some z
  seed : z.seed.Valid e
  port_ : z.port=port e

inductive StationLine (h : StationStore) (addr : Old → ℕ)
    (port : Old → EndPort) : {a b : Old} → Sites table a b → Prop
  | point (p : Old) (z : StationNode) (hold : z.Held h addr port p) :
    StationLine h addr port (.done p)
  | step {p q r : Old} (c : Historical.Cell table p q) {rest : Sites table q r}
      (x y : StationNode) (left : x.Held h addr port p) (right : y.Held h addr port q)
      (next : x.next=addr q) (prev : y.prev=addr p) (tail : StationLine h addr port rest) :
    StationLine h addr port (.step c rest)

variable {book : StationStore} {z u : StationNode} {ss : Sites table p q}
local notation "line_" => StationLine book nameAt portAt_
local notation "stored_" => StationNode.Held book nameAt portAt_

theorem StationLine.first (line : line_ ss) : ∃z,stored_ p z := by
  cases line with
  | point p z hold => exact ⟨z,hold⟩
  | step c x y left => exact ⟨x,left⟩

theorem StationLine.last (line : line_ ss) : ∃z,stored_ q z := by
  induction line with
  | point p z hold => exact ⟨z,hold⟩
  | step _ _ _ _ _ _ _ _ ih => exact ih

theorem StationLine.split {x : Sites table a p} {y : Sites table p b}
    (line : line_ (x.append y)) : line_ x ∧ line_ y := by
  induction x with
  | done a =>
    change line_ y at line
    obtain ⟨z,h⟩ := line.first
    exact ⟨.point a z h,line⟩
  | step c _ ih =>
    cases line with
    | step _ u v l r n p tail =>
      obtain ⟨a,b⟩ := ih tail
      exact ⟨.step c u v l r n p a,b⟩

theorem StationLine.slice (line : line_ whole) (part : whole.Local p q) :
    line_ part.before ∧ line_ part.live ∧ line_ part.after := by
  rw [part.same] at line
  obtain ⟨first_,rest⟩ := line.split
  exact ⟨first_,rest.split⟩

theorem StationNode.Held.unique (x : stored_ p z) (y : stored_ p u) : z=u :=
  Option.some.inj (x.read_.symm.trans y.read_)

theorem StationNode.Held.ne (x : stored_ p z) (y : stored_ q u) (lt : p.point.1<q.point.1) :
    nameAt p≠nameAt q := by
  intro eq
  have same : z=u := Option.some.inj (x.read_.symm.trans ((congrArg book eq).trans y.read_))
  subst u
  exact lt.ne (congrArg Prod.fst (x.seed.1.symm.trans y.seed.1))

end DCH.Merger.Physical.PaperReplace.EqualityIndex
