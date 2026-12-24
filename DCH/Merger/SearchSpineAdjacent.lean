module

public import DCH.Merger.SearchSpanSingle
public import DCH.Merger.SearchSpineFrame
public import DCH.Merger.SearchSpineProbe
import Mathlib.Tactic

/-! Within the portion of the old archive consumed by Replace, the
actual next and previous fields give the uncompressed station order. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

def address (terminal : Point) (p : End) := atGuard terminal p.point

def Adjacent (g : Store) (terminal : Point) (i j : End) :=
  Edge g (address terminal i) (address terminal j)

theorem adjacent_of_free (line : Line a b xs) (valid : Valid g xs)
    (s : Sites table u w) (other : Opposite (K:=K) tab s.bands)
    (geo : Exchange.Geometry S T H K)
    (free : ∀c : PointCertificate T S K, .selected c∉other.ends)
    (sub : s.slots++held other⊆xs) :
    (u::s.records).IsChain (Adjacent g b) := by
  induction s with
  | done => exact List.isChain_singleton _
  | @step i j k cell rest ih =>
    cases cell with
    | forward i j arc data width =>
      cases other with
      | forward _ _ tail =>
        let x : Slot := (i.point,j.point,numericToken arc.saved,signal i,signal j)
        have one := next_guard valid.chain line (sub (show x∈_ from List.mem_cons_self))
        exact List.isChain_cons_cons.mpr ⟨one,ih tail free (fun _ m => sub (List.mem_cons_of_mem x m))⟩
    | reverse e f width neg =>
      cases other with
      | reverse _ _ a y lo hi cells tail =>
        have clear : ∀c : PointCertificate T S K, .selected c∉cells.ends :=
          fun c h => free c (by simp [Opposite.ends,h])
        have later : ∀c : PointCertificate T S K, .selected c∉tail.ends :=
          fun c h => free c (by simp [Opposite.ends,h])
        obtain ⟨piece,same⟩ := cells.reversed_single geo lo hi width (fun _ h => neg _ h) clear
        subst cells
        let x : Slot := ready (a.point,y.point,token piece,signal (.equality a),signal (.equality y))
        change rest.slots++x::held tail⊆xs at sub
        have first := next_guard valid.chain line (sub (List.mem_append_right _ (show x∈_ from List.mem_cons_self)))
        change Edge g (atGuard b a.point) (atGuard b y.point) at first
        rw [lo,hi] at first
        refine List.isChain_cons_cons.mpr ⟨first,ih tail later ?_⟩
        intro x' hit
        rcases List.mem_append.mp hit with left|right
        · exact sub (List.mem_append_left _ left)
        · exact sub (List.mem_append_right _ (List.mem_cons_of_mem _ right))

theorem Resident.adjacent (live : Resident g ss rev)
    (fr : FringeInput part rev v l r' V) (shown : v.old∈upperVertices (S∪T : Finset Point)) :
    (i::part.live.records).IsChain (Adjacent g w.point) := by
  obtain ⟨hd,md,tl,same,_⟩ := part.cut_archive rev
  obtain ⟨A,ca⟩ := cover part.before hd
  obtain ⟨B,cb⟩ := cover part.live md
  obtain ⟨C,cc⟩ := cover part.after tl
  obtain ⟨xs,cv,valid⟩ := live
  have split := segments same ca cb cc
  rw [cv.unique split] at valid
  exact adjacent_of_free split.1 valid part.live md ⟨fr.oldGP,fr.oldDis,fr.cuts,fr.rev⟩
    (fr.unselected shown md) fun _ m =>
    List.mem_append_right _ (List.mem_append_left _ (cb.2.mem_iff.mpr m))

end Spine
end DCH.Merger.ReversePatch
