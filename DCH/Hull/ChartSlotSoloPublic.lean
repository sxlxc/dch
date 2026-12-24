module

public import DCH.Hull.ChartSlotSoloComplete
import Mathlib.Tactic

/-! The post-call addresses are read directly from the returned handle fields. The exact same output list admits both an ordered locator projection and a coordinate projection, with no ownership assumption outside the source table. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.SharedHandle.Creation (Ready)

def read (H : Rows 9) (i : ℕ) : Option Point := do
  let .ptr b ← FingerTree.Code.read H i 0 | none
  let .scalar x ← FingerTree.Code.read H b 0 | none
  let .scalar y ← FingerTree.Code.read H b 1 | none
  pure (x,y)

def table (H : Rows 9) (es : List Item) : Merger.LocatorTable := ⟨locate es,read H⟩

theorem valid {regs : FingerTree.Code.Registers} {I : Merger.Inputs} {dir l r : ℕ}
    {A B : List Cell} {es : List Item}
    (old : Merger.Physical.SharedHandle.Creation.Ready ⟨regs,H⟩ I dir l r A B es) :
    (table H es).Valid I := by
  intro p hp
  have mem := upperVertices_subset _ (mem_upperChain.mp hp)
  have side : ∃d,p∈I.side d := by
    change p∈I.left.toFinset∪I.right.toFinset at mem
    exact (Finset.mem_union.mp mem).elim
      (fun h => ⟨false,List.mem_toFinset.mp h⟩) (fun h => ⟨true,List.mem_toFinset.mp h⟩)
  obtain ⟨d,hit⟩ := side
  obtain ⟨x,hx,rfl⟩ := old.find hit
  obtain ⟨e,he,_,pt,addr⟩ := old.members hx
  obtain ⟨b,entry⟩ := (old.refs e he).1
  obtain ⟨owner,v,oc,base⟩ := entry.owned
  obtain ⟨eq,_,r,lk,xx,yy⟩ := entry.rows owner v oc
  rw [base] at lk
  change read H (locate es x.point)=some x.point
  rw [addr]
  have primary : FingerTree.Code.read H e.addr 0=some (.ptr b) := entry.primary
  rw [read,primary]
  simp [FingerTree.Code.read,lk,xx,yy,eq,pt]

variable {d : JoinDelete.Physical.Directory} {node : ℕ} {w : Word}

structure Public (q : Model) (H K : Rows 9) (w : Word) : Prop where
  before : (table H q.es).Valid q.input
  after_ : (table K q.survivors).Valid q.output
  stable : ∀p∈q.input.visible,p∈q.output.visible →
    (table K q.survivors).locate p=(table H q.es).locate p
  output : let report := q.input.report (q.input.replace q.right q.p [])
           let out := table K q.survivors
           ∃xs : List Cell,w=Merger.Physical.head xs ∧ Merger.Physical.Chain K 1 xs ∧
             xs.map Cell.point=report ∧ JoinDelete.Physical.LocatorPublication.Published K out.locate xs ∧
             (report.map out.locate).map out.deref=report.map some

theorem Returned.public_ (r : Returned q d H K node w) (old : q.Ready H) :
    Public q H K w := by
  have loc := valid r.next
  obtain ⟨xs,head,chain,points,_,stored,_⟩ := r.output.contents
  refine ⟨valid old,loc,r.stable,?_⟩
  dsimp only
  rw [q.replacement,q.report]
  have vis (p) (hp : p∈q.revealed) : p∈q.output.visible := by
    rw [q.shown];exact (List.mem_filter.mp hp).1
  refine ⟨xs,head,chain,points,?_,?_⟩
  · intro x hx
    have seen := vis _ (points ▸ List.mem_map_of_mem hx)
    rw [q.shown] at seen
    change FingerTree.Code.read K x.addr 3=some (.ptr (locate q.survivors x.point))
    rw [Model.stable old seen]
    exact (stored x hx).2.handle
  · rw [List.map_map]
    exact List.map_congr_left (fun p hp => loc p (vis p hp))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
