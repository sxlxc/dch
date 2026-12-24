module

public import DCH.Hull.ChartGroupNativeSearch
import Mathlib.Tactic

/-! The search and all native carry joins of one tagged insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {db : Slot.Table (epochHeight j)}

def slotBank (s : Registers) (m : Rows 6) : Blocks.Work :=
  ⟨(PointerMachine.Store.base (R:=16) (K:=8) s).reg,m⟩

theorem execute_runs (v : Tagged hs hp j) (p : Point) (big room fresh_) (s : Registers)
    (state : Blocks.State v db ids (slotBank s m) m) (old : Over m s.heap)
    (leaf : PointsTo d s.heap (s.reg 22) ((BlockState.primary hs).singleton p).ret)
    (roots : ∀r∈v.data.frame.epoch.head.ranks.flatten,
      Live d s.heap (content m db r) (v.data.frame.epoch.head.blocks.get r)) :
    let f := v.data.frame.epoch.head
    let ins := (v.data.frame.add p big room fresh_).data.primary
    let dest := (v.add p big room fresh_).ret.data.frame.epoch.head
    let price := (Journal.emitAdd v p big room fresh_).primary
    let q := plan (degree j) f.ranks
    ∃t r,execute.Runs s t (88*(j+1)+11340*price+20) (s.size+162*price) ∧
      Extends s.heap t.heap ∧ Over m t.heap ∧ t.reg 12=front (ids.drop q.levels) .nil ∧
      q.retired++f.free=r::dest.free ∧ dest.ranks=q.finish r ∧
      PointsTo d t.heap (t.reg 4) (dest.blocks.get r) ∧ Reports hs d t.heap .nil ins.births (t.reg 23) := by
  let f := v.data.frame.epoch.head
  let step := v.data.frame.add p big room fresh_
  let dest := (v.add p big room fresh_).ret.data.frame.epoch.head
  obtain ⟨stage,pay⟩ := tagged_stages v p big room fresh_ state
  have bound := Blocks.selection_cost v p big
  rw [Blocks.selection_eq] at bound

  obtain ⟨u,probe_,heap,at_,start,blank⟩ := search_runs s db.addr f.ranks state.ready.rank.header
    old state.ready.root state.ready.level big bound
  have present : PointsTo d u.heap (u.reg 4) ((BlockState.primary hs).singleton p).ret := by
    rw [heap,start];exact leaf
  have more : Over m u.heap := by rw [heap];exact old
  have use_ : ∀r∈(plan (degree j) f.ranks).retired, Live d u.heap (content m db r) (f.blocks.get r) := by
    rw [heap]
    intro r hr
    apply roots
    change r∈f.ranks.flatten
    rw [plan_partition (degree j) f.ranks]
    exact List.mem_append_left _ (List.mem_append_left _ hr)
  obtain ⟨t,loop,ext,cursor,result,log⟩ := cascade_runs hs u stage state.ready.rank.unique more at_ present use_
  rw [heap] at ext
  rw [blank] at log
  obtain ⟨r,choice,pick,ranks,_⟩ := Slot.tagged_choice v p big room fresh_
  obtain ⟨_,head,_⟩ := add_origin hs v.data.frame.store (degree j) (rankBudget j) p step.data step.returned
  have eq : step.data.primary.head=dest := head.trans (congrArg Catalog.Store.head step.updated)
  have output := choice.payload
  dsimp only [step] at eq
  rw [eq] at output
  rw [←output] at result
  have both := Routine.seq_runs 11 probe_ loop
  have := probe_.output_size
  exact ⟨t,r,both.mono (by omega) (by omega),ext,old.more ext,cursor.next,pick,ranks,result,log⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
