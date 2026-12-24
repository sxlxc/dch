module

public import DCH.Hull.ChartSlotOwnerCommit
import Mathlib.Tactic

/-! A bottom-rank deletion leaves the addressed slot occupied by an empty block and carries forward the counted representations of all other blocks. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

variable {t : Desk} {k : Rows 6} {b : ℕ}

theorem Minted.waiting (minted : Minted s t w k a b)
    (wait : Waiting v d db ids (handles (ports s)) m w H mate) (rel : Release k (t.reg 25)) :
    Waiting v d db ids (handles (ports t)) m k (H.insert a blankNode) (Function.update mate a b) ∧
    Extends H (H.insert a blankNode) ∧ a∉m := by
  obtain ⟨u,ports_,ok⟩ := wait
  let x : Host 24 := ⟨Function.update u.reg 25 (t.reg 25),k ∪ ∅⟩
  let K := H.insert a blankNode
  have same : x.reg ∘ reg=u.reg ∘ reg := by funext i;fin_cases i <;> rfl
  have handles_ : handles x=handles (ports t) := by
    rw [minted.held,←ports_];funext i;fin_cases i <;> rfl
  have free := ok.start.data.heap.outside minted.newLow
  have ext : Extends H K := extends_insert free _
  have start : Start x k ∅ K (Function.update mate a b) := by
    refine ⟨?_,rfl,(Finmap.disjoint_empty _).symm,rel,minted.keepPacked ok.start.data.heap,
      fun _ => rfl⟩
    rw [same]
    refine ⟨ok.start.ready.1.put _ ?_,fun j i ptr =>
      Finmap.mem_insert.mpr (.inr (ok.start.ready.2 j i ptr))⟩
    intro f;fin_cases f <;> exact fun _ h => by contradiction
  have state : Blocks.State v db ids (slotBank (window x K) m) m := by
    apply state_heap ok.state
    change (Store.base (R:=16) (K:=8) (⟨x.reg ∘ reg,K⟩ : Raw 24)).reg=_
    rw [same];rfl
  refine ⟨⟨x,handles_,start,state,ok.rank.more ext,
    fun i hi => PointsTo.more (ok.roots i hi) ext,ok.empty⟩,ext,?_⟩
  intro ha
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp ha
  obtain ⟨_,hit,_⟩ := ok.rank.lookup rd
  exact free.1 (Finmap.mem_of_lookup_eq_some hit)

theorem bottom_empty (v : Tagged hs hp j) (p : Point) (big live) (bottom : rankZero v p live) :
    ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines=∅ := by
  rw [erased_target]
  have mem := target_member v p live
  refine ((BlockState.primary hs).erase_set _ _ mem).trans ?_
  change (removedLines v p live).erase p=∅
  unfold removedLines
  rw [leaf_lines _ _ _ bottom,Finset.erase_singleton]

theorem empty_root {x : Block rep} (present : Present x) (empty : x.lines=∅) :
    PointsTo d (H.insert a blankNode) (.ptr a) x := by
  have get (f : Fin 9) :
      FingerTree.Code.read (H.insert a blankNode) a f=some (blankNode f) := by
    simp [FingerTree.Code.read]
  refine ⟨present,⟨a,[],rfl,⟨⟨get 1,trivial⟩,⟨get 8,trivial⟩,by simp,trivial⟩,
    ⟨trivial,?_,by simp⟩,?_,fun _ h => (List.not_mem_nil h).elim⟩⟩
  · rw [empty];exact (empty_rep 1).1
  · simpa [blankNode] using get 2

theorem Position.bottom (old : Position v db g book) (p : Point) (big live)
    (bottom : rankZero v p live) : Position (v.erase p big live).ret db g book := by
  obtain ⟨ranks,_,others⟩ := erase_order v p big live
  intro u hu q hq
  rw [ranks] at hu
  by_cases same : u=Slot.target v p live
  · subst u;rw [bottom_empty v p big live bottom,
      show UpperChain ∅=[] from (empty_rep 1).1.symm] at hq;cases hq
  · rw [others _ same] at hq;exact old _ hu q hq

def clearSlot : Code37 := .seq 0 mint submitRoot

theorem clearSlot_runs (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (bottom : rankZero v p live) :
    ∃t k z K mate',clearSlot.Runs s t 27 (s.size+2) ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Waiting (v.erase p big live).ret d db ids (handles (ports t)) k z K mate' ∧
      Kept H w mate K z mate' ∧ (∀q,Located d H q → Located d K q) ∧
      ∀i : Fin 37, 26 ≤ i.val → t.reg i=s.reg i := by
  obtain ⟨u,x,a,b,run,split_,sep,rel,new_⟩ := mint_runs s eq dis wait.release
  obtain ⟨more,ext,off⟩ := new_.waiting wait rel
  have root : PointsTo d (H.insert a blankNode) (u.reg 7)
      ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)) := by
    rw [new_.addr]
    exact empty_root (erased_present v p big live) (bottom_empty v p big live bottom)
  obtain ⟨t,k,z,K,last,regs,heap,free,done_,held,safe⟩ :=
    submit_runs v p big live u more split_ sep (new_.slot.trans ptr) root
      (fun _ i id => (Word.ptr.inj (new_.addr.symm.trans id)) ▸ off)
  have both := Routine.seq_runs 0 run last
  exact ⟨t,k,z,K,_,both.mono le_rfl (max_le le_rfl run.output_size),heap,free,done_,
    (new_.kept H mate).trans held,fun _ loc => safe.located (loc.more ext),
    fun i h => (congrFun regs i).trans (new_.extra _ h)⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
