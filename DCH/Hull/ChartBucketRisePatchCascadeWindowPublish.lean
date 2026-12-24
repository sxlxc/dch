module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowBuild
public import DCH.Hull.ChartSlotGroveEnqueue
import Mathlib.Tactic

/-! Publish the exact local replacement and erasure journal without the single-chunk hypothesis. -/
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

open Writer.Window (PatchAt CursorAt)
open Buckets.PairPage (mask)
open JoinDelete (newlyVisible)
open Buckets.Packet (LineStack)
open Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {D : ℕ → ℕ} {V : Type} {hp : VerticalHeap V D} {j : ℕ}
  {v : Tagged hs hp j} {live : p∈v.data.live} {big : 256≤j}
  {before after_ : List Point} {A : Finset ℕ} {origin : Desk}

abbrev update (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) := (localPatch v p live).ret

theorem visible_patch (seen : Visible v p live) :
    ∃l r,PatchAt (removedLines v p live) p (rankBudget j) (update v p live) l r :=
  Writer.Window.patchAt (v.data.frame.valid (Slot.target v p live)) (Nat.add_pos_left (by decide) _) seen _

theorem addressed (ok : PatchAt (removedLines v p live) p (rankBudget j) (update v p live) before after_)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live) :
    let ps := (update v p live).born.flatMap Piece.points
    (∀q∈ps,Origin c g frame q ∧ g q∈book) ∧ (ps.map g).Nodup := by
  have sorted := upperChain_increasing ((removedLines v p live).erase p)
  rw [ok.result] at sorted
  have pts := (List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.1
  have mem (q) (hq : q∈(update v p live).born.flatMap Piece.points) :
      q∈(v.erase p big live).ret.data.live := by
    have in_ : q∈UpperChain ((removedLines v p live).erase p) := by
      rw [ok.result];exact List.mem_append_left _ (List.mem_append_right _ hq)
    rw [erased_live]
    obtain ⟨ne,prior⟩ := Finset.mem_erase.mp (upperVertices_subset _ (mem_upperChain.mp in_))
    exact Finset.mem_erase.mpr ⟨ne,Lifted.slot_subset v.data.frame _ prior⟩
  exact ⟨fun q hq => ⟨dir.origins _ (mem q hq),dir.allocated _ (mem q hq)⟩,
    List.Nodup.map_on (fun x hx y hy e => dir.distinct (mem x hx) (mem y hy) e)
      (pts.imp fun lt eq => lt.ne (congrArg Prod.fst eq))⟩

def publish : Code37 := .seq 0 build Solo.send

set_option maxRecDepth 6000 in
theorem publish_runs (ok : Layout book w frame s) (hold : Shelved origin s)
    (patch : PatchAt (removedLines v p live) p (rankBudget j) (update v p live) before after_)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (seen : Visible v p live) (arg : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) (tag : c.tag=v.book.tag)
    (release : Release w (s.reg 15)) (off : A⊆w.keys)
    (src : CursorAt A c w (scene s) ((update v p live).born.flatMap Piece.points++after_)
      (update v p live).left)
    (low : Writer.Boundary c (mask w A) fb (s.reg 10) .bottom)
    (high : Writer.Boundary c (mask w A) fb (s.reg 11) .top)
    (unit : s.reg 17=.scalar (rankBudget j)) (count : s.reg 18=.scalar (lineCount (update v p live).born))
    (stack : LineStack c (mask w A) (s.reg 34)
      (((update v p live).retired.flatMap Piece.points).map c.tag).reverse) :
    let z := update v p live
    let n := (revealed v p live).length
    ∃t next k,publish.Runs s t (1344*rankBudget j+224*n+177) (s.size+4+30*rankBudget j+5*n) ∧
      Layout next k frame t ∧ Preserves w k ∧ Release k (t.reg 25) ∧
      Change book next ((z.born.flatMap Piece.points).map g) ∧
      (∀piece∈z.born,Labelled g next piece) ∧
      Saved (ports origin) (ports t) ∧ t.reg 35=origin.reg 35 ∧ t.reg 36=origin.reg 36 ∧
      ReadyQueue c (mask k A) fb (t.reg 19) (Journal.emitErase v p big live).journal.ret := by
  obtain ⟨here,uniq⟩ := addressed patch dir
  obtain ⟨u,next,y,go,mid,ext,free,edit,labels,rs,kept⟩ :=
    build_runs ok patch release off src (Nat.add_pos_left (by decide) _) low high unit count here uniq
  have shelved_ : Shelved origin u :=
    ⟨(kept 26 (by decide)).trans hold.level,(kept 27 (by decide)).trans hold.root,
      (kept 28 (by decide)).trans hold.lo,(kept 29 (by decide)).trans hold.hi,
      (kept 30 (by decide)).trans hold.rel,(kept 35 (by decide)).trans hold.top,
      (kept 36 (by decide)).trans hold.bottom⟩
  obtain ⟨eq,sep,away⟩ := mid.assemble
  have more : A⊆y.keys := by
    intro i h
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (off h)
    exact Finmap.mem_of_lookup_eq_some (ext _ _ rd)
  rw [←kept 34 (by decide)] at stack
  obtain ⟨t,k,send_,heap,dis,add_,rel,regs,top,bot,queue⟩ := Solo.send_runs u shelved_
    eq sep free ((kept 33 (by decide)).trans arg) active more
    (Writer.stack_more stack (Writer.restrict _ ext)) rs
  have run := Routine.seq_runs 0 go send_
  have bound := go.output_size
  refine ⟨t,next,k,run.mono le_rfl ?_,Layout.opened heap dis away,Writer.preserve ext add_,rel,
    edit,labels,regs,top,bot,?_⟩
  · unfold revealed;omega
  rw [visible_journal v p big live seen,←tag]
  simp only [List.map_flatMap] at queue
  exact queue

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
