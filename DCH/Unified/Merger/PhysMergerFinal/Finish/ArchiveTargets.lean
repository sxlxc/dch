module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SweepCertificates
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexReferences
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open TwoPhaseEngine DisjointCoreTwoPhase
open Refine Overlay CertRefine PhysMergerStep
open Exchange Historical
namespace ArchiveNames
variable {x : Data} {b : Bool} {τ : Params} {S T : Finset Point}
  {H : Finset Shortcut} {tab : CandidateTable S} {r : Exchange.Record tab T H}
  {z : SiteData} {u v : Loc} {l : Line} {e : BoundRec} {vs : List Loc}


open Indexing (in_all)
open DisjointCoreCreate (CleanBound)

theorem ray {d : Bool} (ha : l.hitA = some u) (hit : Wing.RayHit x d u l.hitB l.route) :
    x.hitSource l ∧ (∀ v ∈ l.hitB, x.hitPoint v) ∧
    (l.hitB = none → (x.lane d).head? = some u ∨ (x.lane d).getLast? = some u) ∧
    ∀ v ∈ l.hitB, ∃ s ∈ HitBalance.slots x d, HitBalance.edge x d s u v := by
  generalize hb : l.hitB = t at hit
  generalize rt : l.route = p at hit
  cases hit with
  | @edge a b adj =>
    obtain ⟨one,two⟩ := DisjointCoreCreate.Bridge.Consecutive.mem adj
    refine ⟨.inl ⟨rt,by simpa [ha] using in_all one⟩,?_,by simp,?_⟩
    · intro w m
      cases Option.some.inj m
      exact .inl (in_all two)
    intro w m
    cases Option.some.inj m
    exact ⟨.inl u,by simpa [HitBalance.slots] using one,rfl,adj⟩
  | @cut c m =>
    refine ⟨.inr ⟨c,Cut.both m,rt,by simp [ha]⟩,?_,by simp,?_⟩
    · intro w mw
      cases Option.some.inj mw
      exact .inr ⟨c,Cut.both m,.inr rfl⟩
    intro w mw
    cases Option.some.inj mw
    exact ⟨.inr c,by simpa [HitBalance.slots] using m,rfl,rfl⟩
  | wall ext =>
    have m := ext.elim List.mem_of_mem_head? List.mem_of_mem_getLast?
    exact ⟨.inl ⟨rt,by simpa [ha] using in_all m⟩,by simp,fun _ => ext,by simp⟩

theorem line (src : EndAt x b e) (ml : l ∈ e.line) :
    l.a ∈ x.all ∧ l.b ∈ x.all ∧ x.hitSource l ∧ ∀ v ∈ l.hitB, x.hitPoint v := by
  rcases src with ⟨_,_,bare⟩|⟨_,here,ray_⟩
  · obtain ⟨one,two,ha,hb,rt⟩ := bare _ ml
    exact ⟨in_all one,in_all two,.inl ⟨rt,by simp [ha]⟩,by simp [hb]⟩
  obtain ⟨one,two⟩ := here.2 _ ml
  obtain ⟨_,ha,hit⟩ := ray_ _ ml
  have info := ray ha hit
  exact ⟨in_all one,in_all two,info.1,info.2.1⟩

theorem pointers (src : Referenced x b z) (plain : z.owner = none) :
    Indexing.Pointers x z := by
  refine ⟨?_,by simp [plain]⟩
  intro hi _ ml
  cases hi
  · exact line src.lo ml
  exact line src.hi ml

theorem clean (src : EndAt x b e) : CleanBound (x.lane (!b)) e := by
  rcases src with ⟨_,kind,bare⟩|⟨kind,_,ray_⟩
  · exact ⟨fun _ _ m => (bare _ m).2.2,fun bad => Kind.noConfusion (kind.symm.trans bad)⟩
  refine ⟨fun bad => Kind.noConfusion (kind.symm.trans bad),?_⟩
  intro _ _ m wall a ma
  obtain ⟨u,ha,hits⟩ := ray_ _ m
  cases Option.some.inj (ha.symm.trans ma)
  exact (ray ha hits).2.2.1 wall

theorem target (src : EndAt x b e) (h : e.hits HitBalance.anyPair) :
    ∃ s ∈ HitBalance.slots x (!b), e.hits (HitBalance.edge x (!b) s) := by
  obtain ⟨kind,l,ml,_,_,w,mw,_⟩ := h
  rcases src with ⟨_,eq,_⟩|⟨_,_,ray_⟩
  · exact Kind.noConfusion (eq.symm.trans kind)
  obtain ⟨u,ha,hits⟩ := ray_ _ ml
  obtain ⟨s,m,edge⟩ := (ray ha hits).2.2.2 w mw
  exact ⟨_,m,kind,l,ml,_,ha,w,mw,edge⟩

theorem covered {ss : List SiteData} (src : References x b ss) : Indexing.Covered x (!b) ss := by
  intro z m e me
  rcases List.mem_cons.mp me with rfl|me
  · exact target (src z m).lo
  rw [List.mem_singleton.mp me]
  exact target (src z m).hi

end ArchiveNames

end DCH.Unified.Merger.PhysMergerFinal.Finish
