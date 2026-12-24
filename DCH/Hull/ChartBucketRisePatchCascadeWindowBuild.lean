module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowDecorate
public import DCH.Hull.ChartSlotOwnerPinSoloQueue
import Mathlib.Tactic

/-! Materialize a patch and install its owner markers on the same physical rows and release list. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Writer.Window (PatchAt CursorAt materialize patch_runs)
open Buckets.PairPage (mask mask_keep)
open JoinDelete (newlyVisible)
variable {before after_ : List Point} {z : Catalog.Patch} {S : Finset Point}
  {A : Finset ℕ} {h : ℕ}

def startMark : Note := assign (.copy 16 0)
def build : Code37 := .seq 0 (materialize.bank 17) (.seq 0 (startMark.code 0) decorate)
def scene (s : Desk) := (s.base (R:=20) (K:=17)).base (R:=16) (K:=4)

set_option maxRecDepth 4000 in
theorem build_runs (ok : Layout book w frame s) (patch : PatchAt S p h z before after_)
    (release : Release w (s.reg 15)) (off : A⊆w.keys)
    (src : CursorAt A c w (scene s) (z.born.flatMap Piece.points++after_) z.left)
    (pos : 0<h)
    (low : Writer.Boundary c (mask w A) fb (s.reg 10) .bottom)
    (high : Writer.Boundary c (mask w A) fb (s.reg 11) .top)
    (unit : s.reg 17=.scalar h) (count : s.reg 18=.scalar (lineCount z.born))
    (live : ∀p∈z.born.flatMap Piece.points,Origin c g frame p ∧ g p∈book)
    (uniq : ((z.born.flatMap Piece.points).map g).Nodup) :
    let n := (newlyVisible S (S.erase p)).length
    ∃t next k,build.Runs s t (1344*h+224*n+106) (s.size+2+30*h+5*n) ∧
      Layout next k frame t ∧ Preserves w k ∧ Release k (t.reg 15) ∧
      Change book next ((z.born.flatMap Piece.points).map g) ∧
      (∀piece∈z.born,Labelled g next piece) ∧
      Buckets.Stream.Input c (mask k A) fb c.tag (t.reg 16)
        (buildSymbolic z.left z.right z.born).ret ∧
      ∀i : Fin 37, 20 ≤ i.val → t.reg i=s.reg i := by
  obtain ⟨eq,sep,ext⟩ := ok.assemble
  obtain ⟨u,y,run,ready,more,reports⟩ := patch_runs (s.base (R:=20) (K:=17))
    patch ⟨eq,sep,release,off⟩ src pos low high unit count
  let v : Desk := u.extend (s.extra (R:=20) (K:=17))
  have bank := materialize.bank_runs (s.extra (R:=20) (K:=17)) run
  rw [Store.extend_base] at bank
  let a := v.put 0 (v.reg 16)
  have copy := (startMark.sound 0 (s:=v) (t:=a) rfl).1
  have mid : Layout book y frame a := Layout.opened ready.heap ready.apart ext
  obtain ⟨t,k,mark,out,changed,labels,held⟩ :=
    decorate_runs mid (show Buckets.Stream.Input c (mask y A) fb c.tag
      (a.reg 0) (buildSymbolic z.left z.right z.born).ret from reports) (mask_keep y A) live uniq
  have full := Routine.seq_runs 0 bank (Routine.seq_runs 0 copy mark)
  have size : v.size≤s.size+2+30*h+5*(newlyVisible S (S.erase p)).length := bank.output_size
  have bound := patch.fresh
  refine ⟨t,k,y,full.mono (by rw [show startMark.cost=1 from rfl];omega)
    (max_le le_rfl (max_le size size)),out,more,?_,changed,labels,?_,?_⟩
  · rw [held 15 (by decide) (by decide)];exact ready.release
  · rw [held 16 (by decide) (by decide)];exact reports
  intro i hi
  have ne {j : Fin 37} (hj : j.val<20) : i≠j := fun e => Nat.not_lt_of_ge hi (e.symm ▸ hj)
  rw [held i (by omega) (ne (by decide))]
  simp only [a,Store.put,Function.update_of_ne (ne (by decide : (0:Fin 37).val<20))]
  obtain ⟨x,rfl⟩ : ∃x : Fin 17,i=Fin.natAdd 20 x := by
    refine ⟨⟨i.val-20,by omega⟩,Fin.ext ?_⟩
    simp;omega
  simp [v,Store.extend,Store.extra]

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
