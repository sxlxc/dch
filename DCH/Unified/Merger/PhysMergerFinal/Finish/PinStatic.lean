module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinIncoming
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSpan
import Mathlib.Tactic

/-! The location of a lane vertex in a spine cell is independent of the sampled perturbation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set
namespace PinCourse
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Mem)
open DisjointCoreCreate.Bridge
variable {x : Data} {v : Loc} {A : Inputs} {c : Columns}

theorem access (graph : Graph x root h) : Compare.Access x h := by
  constructor
  · intro v m
    rcases m with m|⟨cut,mc,eq⟩
    · exact ⟨_,(graph.baseRows m).1,rfl,rfl,rfl⟩
    obtain ⟨d,n⟩ : ∃ d, cut ∈ x.cuts d :=
      (List.mem_append.mp mc).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
    obtain ⟨l,u⟩ := cut_ends graph n
    have hit : h.lookup v.cache = some (cutPointRow v.point) := by
      rcases eq with rfl|rfl <;> assumption
    exact ⟨_,hit,rfl,rfl,rfl⟩
  · intro d p q pair high
    obtain ⟨⟨_,l,a⟩,_,u,b⟩ := DisjointCoreCreate.Back.link (graph.lanes d) pair
    obtain ⟨_,_,lp,cp,_⟩ := graph.baseRows (inAll pair.mem.1)
    obtain ⟨_,_,lq,cq,_⟩ := graph.baseRows (inAll pair.mem.2)
    cases high
    · exact ⟨⟨_,u,b⟩,_,lp,cp⟩
    exact ⟨⟨_,l,a⟩,_,lq,cq⟩
  intro z m e n
  obtain ⟨d,mem⟩ : ∃ d, z ∈ x.archive d :=
    (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨i,hi,r⟩ := List.mem_iff_getElem.mp mem
  have stored : e.stored x h := by
    have row := (graph.resident d).rows i hi
    simp only [r] at row
    simp only [List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with rfl|rfl
    · exact row.2.1
    exact row.2.2.1
  refine ⟨⟨_,stored.2.1,rfl,rfl,rfl,rfl⟩,stored.1,?_⟩
  intro l ml
  obtain ⟨a,b',hit,src,rest⟩ := stored.2.2 l ml
  exact ⟨⟨_,hit,rfl,rfl,rfl,rfl⟩,a,b',src.point,rest⟩

def prior (h : Heap) (v : Loc) (edge : BoundRec) (high : Bool) : Prop :=
  let s : Mem := ⟨fun i => if i = 13 then .ptr edge.addr else .ptr v.cache,h⟩
  ∃ u, (Compare.probe high false true).exec s = some u ∧ u.reg 14 = Shadow.bit true

theorem prior_iff (ac : Compare.Access x h) (m : Cross.Model τ A I x c)
    (ok : Compare.Uniform x τ) (mv : v ∈ x.all) (mz : z ∈ x.both)
    {b : BoundRec} (mb : b ∈ [z.lo,z.hi]) {high : Bool} {H : Finset Shortcut}
    {e : SiteEnd (A.side d).toFinset (A.side (!d)).toFinset H} (match_ : b.matches τ high e) :
    prior h v b high ↔ e.point.1 ≤ (v.eval τ).1 := by
  let s : Mem := ⟨fun i => if i = 13 then .ptr b.addr else .ptr v.cache,h⟩
  obtain ⟨w,sup,src,val⟩ := Compare.arguments ac m.cert m.pad mz mb false match_
  obtain ⟨u,go,_,res⟩ := Compare.probe_exec (s:=s) true (b:=b) (v:=v) rfl rfl
    (ac.cache v (.inl mv)) (ac.bound z mz b mb).1 src
  have eq : w.test true v = true ↔ e.point.1 ≤ (v.eval τ).1 := ok w sup v mv true _ val
  rw [←eq]
  constructor
  · rintro ⟨t,run,bit⟩
    cases Option.some.inj (go.symm.trans run)
    rw [res] at bit
    cases cur : w.test true v
    · rw [cur] at bit
      contradiction
    rfl
  intro test
  exact ⟨_,go,by rw [res,test]⟩

def inside (h : Heap) (v : Loc) (z : SiteData) :=
  prior h v z.lo false ∧ ¬ prior h v z.hi true

theorem inside_iff (ac : Compare.Access x h) (m : Cross.Model τ A I x c)
    (ok : Compare.Uniform x τ) (mv : v ∈ x.all) (mz : z ∈ spine x) :
    inside h v z ↔ Selective.Located τ c v z := by
  have mem : z ∈ History.plain x z.polarity := by rw [←m.shape.streams];simp [mz]
  obtain ⟨a,b,l,u⟩ := Pin.matches_of_mem m.cert m.pad.legal mem
  have ref := m.shape.bounds (!z.polarity)
  rw [Bool.not_not] at ref
  obtain ⟨lo,hi⟩ := ref z mem a b l u
  have hit := (spine_scan x).sub mz
  rw [inside,Selective.Located,mem_Ico,lo,hi,prior_iff ac m ok mv hit (by simp) l,
    prior_iff ac m ok mv hit (by simp) u,not_le]

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
