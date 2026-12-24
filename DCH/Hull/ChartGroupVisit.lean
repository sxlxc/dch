module

public import DCH.Hull.ChartGroupStages
import Mathlib.Tactic

/-! Run the visit at the address designated by the actual carry.
The last conjunct also checks that the untouched plan can be discarded. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

variable {d : Slot.Table h} {xs' : List (Route h)} {r : Route h}
  {p : Slot.Payload} {roots : Route h → Slot.Payload}

open Outer Catalog
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {cache : Cache (Block rep) h} {bs : Buckets (Route h)}
  {seed out : Block rep} {event : Birth rep} {events : List (Birth rep)}

theorem Visit.run (v : Visit hs m d cache j a ids seed event xs') (s : Wide)
    (start : s.reg 12=.ptr a) (eq : s.heap=m ∪ frame) :
    let cost := (group (BlockState.primary hs) event.inputs).time
    ∃t b xs zs root work,prepare.Runs s t work (s.size+2*2^j) ∧
      t.reg 12=front ids .nil ∧ Job s.heap t.base xs zs root b ∧
      xs.map Cell.value=leaves (payload s.base) (content m d) xs' ∧
      Evaluate (BlockState.primary hs) xs event.inputs zs root event.output cost ∧
      work+cost+(8*zs.length+9)≤charge hs event ∧
      ∃w,release.Runs t.base w (8*zs.length+9) t.size ∧ w.heap=s.heap := by
  obtain ⟨t,b,xs,zs,root,run,next,job,data,num,count⟩ :=
    prepare_runs s start eq v.header v.chain
  have length : event.inputs.length=xs'.length+1 := by rw [v.inputs];simp
  have size : xs'.length+1=2^j := length.symm.trans v.full
  rw [size] at run
  have order := job.order.grouped (length.trans num.symm) v.valid.2.1 v.full
  rw [←v.valid.1] at order
  obtain ⟨w,dispose,free,_⟩ := job.release
  refine ⟨t,b,xs,zs,root,_,run,next,job,data,order,?_,w,dispose,free⟩
  unfold charge;omega

theorem tagged_stages (v : Tagged hs hp j) (p : Point) (big room fresh)
    {d : Slot.Table (epochHeight j)} {s : Blocks.Work} (ok : Blocks.State v d ids s m) :
    let g := degree j
    let f := v.data.frame.epoch.head
    let result := (v.data.frame.add p big room fresh).data.primary
    let leaf := ((BlockState.primary hs).singleton p).ret
    Stages hs m d f.blocks (degreeLog j) ids leaf result.births
      (readJournal hs g 0 f.blocks leaf f.ranks).result.final
      (ids.drop (plan g f.ranks).levels) (plan g f.ranks).retired ∧
    (result.births.map (charge hs)).sum≤54*(Journal.emitAdd v p big room fresh).primary := by
  let f := v.data.frame.epoch.head
  let g := degree j
  let leaf := ((BlockState.primary hs).singleton p).ret
  let q := readJournal hs g 0 f.blocks leaf f.ranks
  have normal : DCH.Blocks.normalized g (f.ranks.map List.length) := by
    have bound : 2≤g := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1
    have schedule : f.ranks.map List.length=DCH.Blocks.schedule g v.data.frame.epoch.count :=
      v.data.frame.epoch.valid.2.1.1
    rw [schedule];exact (DCH.Blocks.schedule_spec bound _).1
  obtain ⟨full,cost⟩ := stages hs f.blocks leaf (degreeLog j) 0 ok.ready.rank.header
    ok.ready.rank.rows normal (Lifted.add_apart v.data.frame p fresh)
  obtain ⟨r,choice,_,_,_⟩ := Slot.tagged_choice v p big room fresh
  have sub : q.result.work≤(f.insert hs g p).time := by
    unfold Head.insert
    dsimp only
    split <;> dsimp only [q,leaf] <;> omega
  have eq := (readJournal_ok hs g 0 f.blocks leaf f.ranks).1
  dsimp only
  rw [choice.births,←eq]
  exact ⟨full,cost.trans (Nat.mul_le_mul_left 54
    (sub.trans (Slot.primary_time hs v.data.frame.store g (rankBudget j) p)))⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
