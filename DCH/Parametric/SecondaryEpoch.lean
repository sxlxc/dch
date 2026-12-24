module

public import DCH.Parametric.SecondaryLookup
public import DCH.Parametric.BaseQueryMachine
import Mathlib.Tactic

/-! Actual mutable resident headers supply both calls of a bootstrap epoch.
The contact clock follows its adaptive path even for infeasible probes. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.SecondaryEpoch
open PointerMachine IntervalTree Parametric Cslib.Algorithms.Lean Incremental
open Parametric.SecondaryHeader Incremental.NeighborPayload
open Incremental.ResidentBase (Image)
open IntervalTree.Sentinels.Symbolic
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (rootPath)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open scoped Classical

def model (v : Image) : Base := ⟨tree v,v.inputs.map InputRows.Cell.point,none,none⟩

theorem represented {h r a v n} (rep : At h r a v n) : baseHeap.rep (model v) v.points n :=
  ⟨rfl,rfl,rep.state.input.distinct,rep.count,rep.state.geometry,rfl⟩

def verticalTime (v : Image) := MutableQueries.rate timeTest*(2*logBudget v.points.card+2)+5

theorem vertical_lookup {base : HeapFrame.Rows 4} {domain : ℕ→Prop} {image : ℕ→Image}
    (stored : ∀i,domain i → ∃ a,ReadAt base i a (image i)) :
    VerticalFold.Lookup (K:=13) (lookup4 timeTest) domain (fun i => (image i).points) base
      (fun i => verticalTime (image i)) 0 := by
  intro s i n d hi pos held ptr num den
  obtain ⟨a,rep⟩ := stored i hi
  have at_ := rep.mono (k:=s.heap) (fun j hj => by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hj
    exact (held j row rd).trans rd.symm)
  let q : Ratio := ⟨n,d,pos⟩
  obtain ⟨u,run,mem,reply⟩ := vertical4 at_ ptr q num den
  obtain ⟨ok,bound⟩ := seek_correct at_.index.geometry q.value
  refine ⟨u,_,run.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _) le_rfl,mem,reply,?_⟩
  cases eq : (seek (tree (image i)) q.value).ret with
  | none => exact ok.vacant.mp eq
  | some z =>
    obtain ⟨b,rfl⟩ := ok.answer _ eq
    exact ⟨b.stored,b.rightActive⟩

def verticalQ := RegisterMap.program (lookup4 timeTest) (VerticalFold.secondaryLayout 13)
def vertical := VerticalQueryMachine.program verticalQ
def verticalRate := 2*MutableQueries.rate timeTest+5

theorem vertical_phases {j S tag epoch} (geom : QueryRep j baseHeap.toVerticalHeap S tag epoch)
    (q : Ratio) (s : VerticalFold.Mem 13) (address : ℕ→ℕ) (image : ℕ→Image)
    (rep : VerticalQueryMachine.RootAt address s.base (RecordKeys.Root.named tag epoch.tree.root))
    (num : s.base.reg 1=.scalar q.num) (den : s.base.reg 2=.scalar q.den)
    (indexed : ∀ i∈rootPath q.value (RecordKeys.Root.named tag epoch.tree.root),
      (∃ a,ReadAt s.heap (address i) a (image (address i))) ∧
      ∃ n≤j^4,baseHeap.rep (epoch.db.heaps i).heap (image (address i)).points n) :
    let T := 40*((36*baseHeap.factor+13)*j)
    ∃ u ans,VerticalQueryMachine.Phases verticalQ s u (35+(verticalRate+79)*T) (s.size+T) ∧
      PointReply (K:=2) (VerticalFold.mergeMem u.base) ans ∧ DirectionalAnswer S q.value ans ∧ u.heap=s.heap := by
  let f := fun (a : Base) (x : ℝ) => (⟨(baseVertical a x).ret,logBudget (j^4)⟩ : TimeM ℕ (Option Point))
  have valid {a B n} (ok : baseHeap.rep a B n) (_ : n≤j^4) :
      DirectionalAnswer B q.value (f a q.value).ret ∧ (f a q.value).time≤baseHeap.factor*logBudget (j^4) := by
    refine ⟨baseVertical_directional ok _,?_⟩
    change logBudget _ ≤ 24*(1100+1)*logBudget _
    omega
  let path := rootPath q.value (RecordKeys.Root.named tag epoch.tree.root)
  have stored (i) (hi : i∈path.map address) : ∃ a,ReadAt s.heap i a (image i) := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    exact (indexed k hk).1
  apply VerticalQueryMachine.epoch_phases geom f q valid _ s address (fun i => (image i).points) (fun i => verticalTime (image i)) 0 verticalRate rep num den
    (VerticalFold.install_secondary (vertical_lookup stored)) (fun i hi => (indexed i hi).2)
  intro i hi
  obtain ⟨n,cap,ok⟩ := (indexed i hi).2
  have le := Rebuild.logBudget_mono (ok.2.2.2.1.trans cap)
  change MutableQueries.rate timeTest*(2*_+2)+5 ≤ (2*MutableQueries.rate timeTest+5)*(logBudget (j^4)+1)
  nlinarith [Nat.mul_le_mul_left (2*MutableQueries.rate timeTest) le]

theorem vertical_epoch {j S tag epoch} (geom : QueryRep j baseHeap.toVerticalHeap S tag epoch)
    (q : Ratio) (s : VerticalFold.Mem 13) (address : ℕ→ℕ) (image : ℕ→Image)
    (rep : VerticalQueryMachine.RootAt address s.base (RecordKeys.Root.named tag epoch.tree.root))
    (num : s.base.reg 1=.scalar q.num) (den : s.base.reg 2=.scalar q.den)
    (indexed : ∀ i∈rootPath q.value (RecordKeys.Root.named tag epoch.tree.root),
      (∃ a,ReadAt s.heap (address i) a (image (address i))) ∧
      ∃ n≤j^4,baseHeap.rep (epoch.db.heaps i).heap (image (address i)).points n) :
    let T := 40*((36*baseHeap.factor+13)*j)
    ∃ u ans,vertical.Runs s u (35+(verticalRate+79)*T) (s.size+T) ∧
      PointReply (K:=2) (VerticalFold.mergeMem u.base) ans ∧ DirectionalAnswer S q.value ans ∧ u.heap=s.heap := by
  obtain ⟨u,ans,phases,rest⟩ := vertical_phases geom q s address image rep num den indexed
  exact ⟨u,ans,phases.runs _,rest⟩

def contactQ := lookup4 (endpointTest true)
def contactProgram := ContactQueryMachine.program (RegisterMap.program contactQ (ContactQueryMachine.secondaryLayout 13))
def contactRate := MutableQueries.rate (endpointTest true)+5

theorem contact_epoch {j S tag epoch} (geom : QueryRep j baseHeap.toVerticalHeap S tag epoch)
    (q : Point) (s : ContactQueryMachine.Mem 13) (address : ℕ→ℕ)
    (rep : RecordKeys.VerticalPathMachine.RootRep address (ContactQueryMachine.low s.base)
      (RecordKeys.Root.named tag epoch.tree.root))
    (point : s.base.reg 1=.scalar q.1 ∧ s.base.reg 2=.scalar q.2)
    (indexed : let look := fun i => baseHeap.contact (epoch.db.heaps i).heap q
      ∀i∈ContactQueryMachine.rootVisits look q (RecordKeys.Root.named tag epoch.tree.root),
        ∃ a v,ReadAt s.heap (address i) a v ∧ tree v=(epoch.db.heaps i).heap.chain) :
    let T := 40*((36*baseHeap.factor+13)*j)
    ∃ u ans,contactProgram.Runs s u (20+(contactRate+68)*T) s.size ∧ u.heap=s.heap ∧
      PointReply (K:=7) u.base ans ∧ ((Envelope.activity S q).Nonempty → BoundAnswer S q ans) := by
  let look := fun i => baseHeap.contact (epoch.db.heaps i).heap q
  let ids := ContactQueryMachine.rootVisits look q (RecordKeys.Root.named tag epoch.tree.root)
  let time := fun i => MutableQueries.rate (endpointTest true)*(look i).time+5
  apply ContactQueryMachine.query_epoch geom _ s q address time 0 contactRate rep point
  · apply ContactQueryMachine.install_secondary
    intro m i hi same ptr x y
    obtain ⟨a,v,rd,key⟩ := indexed i hi
    obtain ⟨u,run,mem,reply⟩ := contact4 (s:=m) (same ▸ rd) ptr q x y
    rw [key] at run reply
    exact ⟨u,run,mem,reply⟩
  · dsimp only
    intro i _
    dsimp only [time,contactRate]
    nlinarith

end DCH.Primal.Physical.SecondaryEpoch
