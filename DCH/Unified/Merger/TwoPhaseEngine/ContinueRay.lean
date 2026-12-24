module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedRoute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {s : State}

variable {vs : List Loc} {tip : Loc} {k : Cut} {i : ℕ} {out : Line}

def ExteriorRay (x : Data) (sd : Bool) (τ : Params) (f : Heap) (c : PointCertificate S T G)
    (j : ColumnRay.Shot) (back : Bool) (tip : Loc) (vs : List Loc) (out : Line) :=
  let ts := Direct.samples x sd back vs
  ts ≠ [] ∧ DisjointCoreTwoPhase.Path f back j.stop (.ptr tip.addr) ts ∧
    tests x sd back j vs ≤ (charged τ c x sd back j vs).length + 3 ∧
    ∃ a b rt, Landing x sd τ f c j back (.ptr tip.addr) ts a b rt ∧ out = record j.line a b rt

theorem ExteriorRay.direct (ray : ExteriorRay x sd τ f c j back tip vs out) :
    Route x sd τ f c j back (.ptr tip.addr) vs (charged τ c x sd back j vs) out := by
  obtain ⟨_,path,bill,a,b,rt,land,rfl⟩ := ray
  exact ⟨List.Sublist.refl _,_,_,_,_,path,land,rfl,bill.trans (by omega)⟩

theorem Covered.miss (cover : Covered x sd f j back k i tip)
    (pass : Scan.side j.line (outerTip back k) = true)
    (ray : ExteriorRay x sd τ f c j back tip vs out) :
    Route x sd τ f c j back (.ptr i) vs (charged τ c x sd back j vs) out := by
  obtain ⟨ne,path,bill,a,b,rt,land,rfl⟩ := ray
  obtain ⟨_,lk,_,nxt⟩ := cover.read
  unfold Scan.side at pass
  refine ⟨List.Sublist.refl _,_,_,_,_,cover.extend path,?_,rfl,?_⟩
  · obtain ⟨hit,ori,br⟩ := land
    refine ⟨?_,ori,br⟩
    simp only [lastAt,exit,pass,ite_true,field,lk,Option.map_some,Option.getD_some,nxt]
    cases eq : Direct.samples x sd back vs with
    | nil => exact (ne eq).elim
    | cons v ts => rw [eq] at hit;exact hit
  · simp only [Direct.swept,pass,ite_true,List.length_cons]
    unfold tests at bill
    omega

theorem setup_of_plan (p : ColumnRay.Plan x sd τ f c j back vs) : Setup x sd τ f c j back :=
  ⟨p.opposite,p.apart,p.head,p.other,p.off,p.pending,p.line,p.pivot,p.neighbor,
   ⟨_,p.ca,rfl,rfl,rfl⟩,⟨_,p.cb,rfl,rfl,rfl⟩,p.edge,p.origin,p.vertex⟩

theorem impact_of_hit {a : Loc} {b : Option Loc} {bit : Word} (hit : Scan.Hit f back cur bit a b) :
    ∃ rt, Impact f back cur bit a b rt := by
  cases hit with
  | wall lk ca => exact ⟨_,.wall lk ca⟩
  | edge lk ca no nx rd pay ord => exact ⟨_,.edge lk ca no nx rd pay ord⟩
  | cut lk own rd => exact ⟨_,.cut _ lk own rd rfl rfl⟩

theorem exterior_of_plan (live : Direct.Live x f sd)
    (inj : Set.InjOn Loc.addr {u | u ∈ x.lane sd})
    (p : ColumnRay.Plan x sd τ f c j back vs) (ord : vs.Pairwise (Scan.Before τ))
    (path : DisjointCoreTwoPhase.Path f back j.stop (.ptr tip.addr) (Direct.samples x sd back vs))
    (mem : tip ∈ x.lane sd) : ∃ out, ExteriorRay x sd τ f c j back tip vs out := by
  obtain ⟨a,b,hit,orient,br⟩ := ColumnRay.located live inj p.aligned path
    (h:=f) (fun _ _ rd => rd) (.inr ⟨_,mem,rfl⟩) p.wall
  obtain ⟨rt,imp⟩ := impact_of_hit hit
  exact ⟨_,p.aligned.nonempty,path,tests_charged p ord,a,b,rt,⟨imp,orient,.inl br⟩,rfl⟩

end Wing
end DCH.Unified.Merger.TwoPhaseEngine
