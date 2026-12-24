module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.Tiling
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Axis
open Overlay Historical Seeding Exchange Set
open DisjointCoreWindow.History (Ranges Corresponds)
variable {S T : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable S}
  {other : CandidateTable T} {t : Params} {c : Columns} {d : Bool}
  {e f : EdgeEquality S T G} {i j : EdgeEquality T S K}
  {l h : ℝ} {xs ys zs : List SiteData}

variable {x : Data} {A I : Inputs} {u : Name}

structure Shape (t : Params) (A : Inputs) (x : Data) (c : Columns) : Prop where
  nonempty : spine x ≠ []
  streams : ∀ d, (spine x).filter (fun z => z.polarity == d) = History.plain x d
  order : Ordered x c
  bounds : ∀ d, Reflects t (A.side (!d)).toFinset (A.side d).toFinset
    (x.family t d) (History.plain x (!d)) c

theorem shape (cert : BareCertificate t A x) (pad : TieBookWrapper.Padded I A)
    {a b : Point} (nest : Rim.Nested A.left.toFinset A.right.toFinset a b)
    (p : History.Pair t A.left.toFinset A.right.toFinset
      (x.family t true) (x.family t false) (History.plain x false) (History.plain x true)) :
    Shape t A x (columns t A x) := by
  obtain ⟨ps,eq,rows⟩ := History.realize (cert.directions false).archive (pad.legal.side_canonical true)
  obtain ⟨qs,eq',rows'⟩ := History.realize (cert.directions true).archive (pad.legal.side_canonical false)
  have w := p.strip
  have fw := History.ranges w.toGeometry p.range eq
  have rev := p.reverseRange
  rw [←w.lo,←w.hi] at rev
  have bw := History.ranges w.flip.toGeometry rev eq'
  have pol (d) (z) (m : z ∈ History.plain x d) :=
    (cert.directions d).polarity _ (Data.mem_serial.mp (List.mem_filter.mp m).1)
  have path := alternate w.toGeometry w.lo w.hi (first nest w p.range) w.width.le fw bw
    (onLane rows (pol false) (reflects pad cert true))
    (onLane rows' (pol true) (reflects pad cert false))
  have fuel : (History.plain x false).length + (History.plain x true).length ≤ x.both.length := by
    rw [Data.both,List.length_append,←(x.serial_perm false).length_eq,←(x.serial_perm true).length_eq]
    exact Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..)
  obtain ⟨tiles,lane,otherLane⟩ := path.exact_ fuel
  change Tiles _ _ _ (spine x) at tiles
  refine ⟨?_,?_,tiles.ordered,reflects pad cert⟩
  · intro nil
    rw [nil] at tiles
    have eq : ∀ {l h}, Tiles (columns t A x) l h [] → l = h := by intro l h s;cases s;rfl
    exact w.width.ne (eq tiles)
  intro d
  cases d
  · exact lane
  exact otherLane

theorem same_input {B : Inputs} (ca : Certificate t A x) (cb : Certificate t B x) : A = B := by
  have left : A.left = B.left := (ca.directions false).source.symm.trans (cb.directions false).source
  have right : A.right = B.right := (ca.directions true).source.symm.trans (cb.directions true).source
  cases A;cases B;congr

theorem same_input_before {B : Inputs} (ca : BareCertificate t A x) (cb : BareCertificate t B x) : A = B := by
  have left : A.left = B.left := (ca.directions false).source.symm.trans (cb.directions false).source
  have right : A.right = B.right := (ca.directions true).source.symm.trans (cb.directions true).source
  cases A;cases B;congr

theorem initial (logic : Logical x I ∅ u) :
    ∀ᶠ t in levels, ∀ A, Certificate t A x → Shape t A x (columns t A x) := by
  filter_upwards [logic.geometry,History.from_logical logic true,seed_nested logic.legal]
    with t facts pair nest A ca
  obtain ⟨pad,cert,_⟩ := facts
  obtain rfl := same_input ca cert
  obtain ⟨_,_,n⟩ := nest
  exact shape cert.bare pad n pair.some

end Axis

end DCH.Unified.Merger.SpineCore.Init
