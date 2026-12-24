module

public import DCH.Hull.ChartSlotGroveSkip
import Mathlib.Tactic

/-! A descent receipt retains all pending calls and both return words per skipped pair. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

structure Destination (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (K : Rows 9) where
  heap : Rows 9
  scene : Layer hs ranks d p heap
  terminal : Vertical scene.prior (d.base p) scene.nodeOf scene.z.addr 0
  more : Extends heap K
  back : Word

/-- The original two cache tables of every skipped pair and both physical
return links remain available to the caller on the final stack. -/
inductive Reached (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (K : Rows 9) :
    Rows 9 → ℕ → Merger.Physical.Cell → ℕ → Rows 9 → Word → Destination hs ranks d p K → Finset Point → Prop
  | halt {H : Rows 9} (v : Layer hs ranks d p H)
      (base : Vertical v.prior (d.base p) v.nodeOf v.z.addr 0)
      (more : Extends H K) (w : Word) :
      Reached hs ranks d p K H v.root v.x 0 K w ⟨H,v,base,more,w⟩ v.lines
  | push {H J : Rows 9} {w : Word} {n : ℕ} {dest : Destination hs ranks d p K}
      (v : Layer hs ranks d p H) (tail : Trail hs ranks d p v.prior v.nodeOf v.z (n+1) v.chosen.lines)
      (more : Extends H J)
      (back : FingerTree.Code.read K v.x.addr 4=some w)
      (next_ : FingerTree.Code.read K v.y.addr 4=some (.ptr v.x.addr))
      (step : Reached hs ranks d p K v.prior v.nodeOf v.z n (v.stack J w) (.ptr v.y.addr) dest v.chosen.lines) :
      Reached hs ranks d p K H v.root v.x (n+1) J w dest v.lines

theorem stacked (v : Layer hs ranks d p H)
    (tail : Trail hs ranks d p v.prior v.nodeOf v.z (n+1) v.chosen.lines)
    (more : Extends H J) (links : Backlinks (v.stack J w) K (2*n+3)) :
    Backlinks J K (2*(n+1)+3) ∧
    FingerTree.Code.read K v.x.addr 4=some w ∧
    FingerTree.Code.read K v.y.addr 4=some (.ptr v.x.addr) := by
  have upper := (Above.extend more).path (v.path tail.path)
  have mid := (Above.extend more).path (v.mid_path tail)
  simp only [id_eq] at upper mid
  obtain ⟨one,back⟩ := back_link upper w
  obtain ⟨two,next_⟩ := Backlinks.return_ (one.path mid) v.x.addr
  rw [Nat.mul_succ] at one two upper mid ⊢
  have both := two.compose links
  refine ⟨one.compose both,?_,?_⟩
  · rw [FingerTree.Code.read,both.unchanged (one.path upper)]
    exact back
  · rw [FingerTree.Code.read,links.unchanged (two.path (one.path mid))]
    exact next_

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
