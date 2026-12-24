module

public import DCH.Incremental.VerticalMachine
public import DCH.Incremental.ContactMachine
public import DCH.Parametric.VerticalQueryMachine
public import DCH.Parametric.ContactQueryMachine
import Mathlib.Tactic

/-! The first arbitrary-time bootstrap with concrete vertical and contact
searches in its resident incremental chains. All query work runs on one pointer machine. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.BaseQueryMachine
open PointerMachine IntervalTree Parametric Cslib.Algorithms.Lean
open IntervalTree.Sentinels.Symbolic
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (rootPath)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open Incremental.VerticalMachine

def program := VerticalQueryMachine.program (RegisterMap.program query (VerticalFold.secondaryLayout 3))

/-- The geometric epoch and its physical indexes are preconditions. The
lookup program and its time/peak bounds have no secondary-call hypothesis. -/
theorem query_epoch {j S tag epoch} (geom : QueryRep j baseHeap.toVerticalHeap S tag epoch)
    (q : Ratio) (s : VerticalFold.Mem 3) (address : ℕ → ℕ) (resident : ℕ → Finset Point)
    (rep : VerticalQueryMachine.RootAt address s.base (RecordKeys.Root.named tag epoch.tree.root))
    (num : s.base.reg 1=.scalar q.num) (den : s.base.reg 2=.scalar q.den)
    (indexed : ∀ i ∈ rootPath q.value (RecordKeys.Root.named tag epoch.tree.root),
      At s.heap (address i) (resident (address i)) ∧
      ∃ history ≤ j^4, baseHeap.rep (epoch.db.heaps i).heap (resident (address i)) history) :
    let T := 40*((36*baseHeap.factor+13)*j)
    ∃ u ans, program.Runs s u (35+123*T) (s.size+T) ∧
      PointReply (K:=2) (VerticalFold.mergeMem u.base) ans ∧ DirectionalAnswer S q.value ans ∧ u.heap=s.heap := by
  let f := fun (a : Base) (x : ℝ) =>
    (⟨(baseVertical a x).ret,logBudget (j^4)⟩ : TimeM ℕ (Option Point))
  have model {a B n} (h : baseHeap.rep a B n) (_ : n≤j^4) :
      DirectionalAnswer B q.value (f a q.value).ret ∧ (f a q.value).time ≤ baseHeap.factor*logBudget (j^4) := by
    refine ⟨baseVertical_directional h _,?_⟩
    change logBudget _ ≤ 24*(1100+1)*logBudget _
    omega
  let path := rootPath q.value (RecordKeys.Root.named tag epoch.tree.root)
  have localRep (i) (hi : i ∈ path.map address) : At s.heap i (resident i) := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    exact (indexed k hk).1
  have clocks (i) (hi : i∈path) : 24*logBudget (resident (address i)).card+20 ≤ 44*((f (epoch.db.heaps i).heap q.value).time+1) := by
    obtain ⟨n,cap,ok⟩ := (indexed i hi).2
    have le : (resident (address i)).card ≤ n := ok.2.2.2.1
    have lg := Rebuild.logBudget_mono (le.trans cap)
    change _ ≤ 44*(logBudget (j^4)+1)
    omega
  exact VerticalQueryMachine.query_epoch geom f q model _ s address resident _ 0 44 rep num den
    (secondary localRep) (fun i hi => (indexed i hi).2) clocks

def contactProgram := ContactQueryMachine.program
  (RegisterMap.program Incremental.ContactMachine.query (ContactQueryMachine.secondaryLayout 9))

/-- The adaptive contact queries use the exact incremental trees stored in
the geometric epoch. An infeasible local query still supplies the modeled
response to the routing code. The machine allocates no temporary cells. -/
theorem contact_epoch {j S tag epoch} (geom : QueryRep j baseHeap.toVerticalHeap S tag epoch)
    (q : Point) (s : ContactQueryMachine.Mem 9) (address : ℕ → ℕ)
    (rep : RecordKeys.VerticalPathMachine.RootRep address (ContactQueryMachine.low s.base)
      (RecordKeys.Root.named tag epoch.tree.root))
    (point : s.base.reg 1=.scalar q.1 ∧ s.base.reg 2=.scalar q.2)
    (indexed : let look := fun i => baseHeap.contact (epoch.db.heaps i).heap q
      ∀ i ∈ ContactQueryMachine.rootVisits look q (RecordKeys.Root.named tag epoch.tree.root),
        Incremental.ContactMachine.AtTree s.heap (address i) (epoch.db.heaps i).heap.chain) :
    let T := 40*((36*baseHeap.factor+13)*j)
    ∃ u ans, contactProgram.Runs s u (20+110*T) s.size ∧ u.heap=s.heap ∧
      PointReply (K:=7) u.base ans ∧ ((Envelope.activity S q).Nonempty → BoundAnswer S q ans) := by
  let look := fun i => baseHeap.contact (epoch.db.heaps i).heap q
  let ids := ContactQueryMachine.rootVisits look q (RecordKeys.Root.named tag epoch.tree.root)
  let time := fun i => 42*(look i).time+16
  have sec : ContactQueryMachine.Secondary
      (RegisterMap.program Incremental.ContactMachine.query (ContactQueryMachine.secondaryLayout 9))
      address s.heap q look ids time 0 := by
    apply ContactQueryMachine.install_secondary
    intro m i hi same ptr x y
    have tree : Incremental.ContactMachine.AtTree m.heap (address i) (epoch.db.heaps i).heap.chain :=
      same ▸ indexed i hi
    exact Incremental.ContactMachine.query_runs tree q ptr x y
  have clocks (i) (_ : i∈ids) : time i ≤ 42*((look i).time+1) := by
    dsimp only [time]
    omega
  exact ContactQueryMachine.query_epoch geom _ s q address time 0 42 rep point sec clocks

end DCH.Primal.Physical.BaseQueryMachine
