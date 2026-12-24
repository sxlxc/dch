module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSafe
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open AdjacentRun
variable {dst : Data} {us : List Loc}


open TwoPhaseEngine Refine Overlay Historical
variable {J : Inputs} {line : Line} {end_ : BoundRec} {point : Point} {E : Finset Point}


def Exits (τ : Params) (x : Data) (d : Bool) (T E : Finset Point) :=
  ∀ z ∈ x.archive (!d), ∀ e ∈ [z.lo,z.hi], e.kind = .established →
    ∀ line ∈ e.line, ∃ y ∈ E, y ∈ upperClosure T ∧ line.exitAt τ y

theorem Exits.of_selected {Q : Finset (PointCertificate S T H)}
    (sel : FourHits.Selected τ (x.archive (!d)) Q)
    (sub : MarkerGap.selectedMarkers Q ⊆ E) : Exits τ x d T E := by
  intro z mz e me kind line ml
  obtain ⟨hi,rfl⟩ : ∃ hi, e = z.endAt hi := by
    rcases List.mem_cons.mp me with rfl|m
    · exact ⟨false,rfl⟩
    exact ⟨true,List.mem_singleton.mp m⟩
  obtain ⟨c,mc,_,_,l,mem,_,_,at_⟩ := sel _ mz hi kind
  cases Option.some.inj (mem.symm.trans ml)
  have closed : IsClosed (clippedRegion (upperClosure T) H) :=
    (isClosed_upperClosure _).inter
      (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  have valid (y) (p : y ∈ frontier (clippedRegion (upperClosure T) H)) : y ∈ upperClosure T :=
    (mem_clippedRegion.mp (closed.closure_eq ▸ p.1)).1
  cases hi
  · exact ⟨_,sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mc)),valid _ c.rightExit,at_⟩
  exact ⟨_,sub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ mc)),valid _ c.leftExit,at_⟩

theorem Exits.renew (exits : Exits τ x d T E) (lab : Relabeled x dst) :
    Exits τ dst d T E := by
  intro z mz e me kind line ml
  rw [lab.archive] at mz
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mz
  obtain ⟨bound,mb,rfl⟩ : ∃ b ∈ [u.lo,u.hi], e = Incident.bound lab.tags b := by
    rcases List.mem_cons.mp me with rfl|m
    · exact ⟨_,List.mem_cons_self,rfl⟩
    exact ⟨_,by simp,List.mem_singleton.mp m⟩
  change line ∈ bound.line.map (Incident.line lab.tags) at ml
  obtain ⟨l,mem,rfl⟩ := Option.map_eq_some_iff.mp ml
  obtain ⟨p,mp,valid,a,ma,rest⟩ := exits u mu bound mb kind _ mem
  refine ⟨p,mp,valid,Relabel.loc lab.tags a,?_,?_⟩
  · exact Option.map_eq_some_iff.mpr ⟨_,ma,rfl⟩
  cases hit : l.hitB with
  | none =>
    rw [hit] at rest
    simp only [Incident.line,hit,Option.map_none]
    exact rest
  | some b =>
    rw [hit] at rest
    simp only [Incident.line,hit,Option.map_some]
    exact rest

theorem Frame.unused (fr : Frame x h root d us gone cs g)
    (legal : J.Legal) (track : Tracked x J τ d)
    {gap : MarkerGap (J.side (!d)).toFinset (J.side d).toFinset (x.family τ d)}
    (inc : us ⊆ x.lane d)
    (run : gap.eligible (protectedCuts gap) = us.map (Loc.eval τ))
    (exits : Exits τ x d (J.side d).toFinset E) (clear : ∀ y ∈ E, y.1 ∉ gap.slab) :
    Unused x d gone := by
  intro z mz e me c mc hit
  have old : c ∈ x.cuts d := fr.order.subset (List.mem_append_left _ mc)
  let w : Shortcut := ⟨c.left.eval τ,c.right.eval τ,track.valid c old⟩
  have ev : c.symbolic.evalOption τ = some w := SymShortcut.evalOption_eq_some rfl rfl
  obtain ⟨_,_,br,_⟩ := fr.state.guards d c old
  obtain ⟨v,mv,mark⟩ := br.nonempty
  have retired := (extent_slice legal track run inc old ev mv mark).mpr (fr.seen _ mc _ mv mark)
  obtain ⟨kind,l,m,_,ha,_,hb,rfl,rfl⟩ := hit
  obtain ⟨y,my,valid,a,ma,meet⟩ := exits z mz e me kind _ m
  have same : a = c.left := Option.some.inj (ma.symm.trans ha)
  subst a
  change l.hitB = some c.right at hb
  rw [hb] at meet
  have on_ : y.2 = w.height y.1 := by
    rw [←meet.2]
    exact Capacity.second_height (track.valid c old) meet.1
  obtain ⟨t,le,mem⟩ := valid
  exact clear y my (retired ⟨t,on_.ge.trans le,mem⟩)

theorem AdjacentRun.Processed.safe (p : Processed x h root d us dst g t gone)
    (legal : J.Legal) (track : Tracked x J τ d)
    {gap : MarkerGap (J.side (!d)).toFinset (J.side d).toFinset (x.family τ d)}
    (inc : us ⊆ x.lane d)
    (run : gap.eligible (protectedCuts gap) = us.map (Loc.eval τ))
    (exits : Exits τ x d (J.side d).toFinset E) (clear : ∀ y ∈ E, y.1 ∉ gap.slab)
    (ord : ArchiveNames.Ordinary x) (cross : ArchiveNames.Crossings x) :
    SafeLines x gone := by
  rcases p.trace with ⟨_,rfl,_⟩|⟨cs,k,m,strip,_⟩
  · simp [SafeLines]
  obtain ⟨_,fr,_⟩ := strip.trace
  exact (fr.unused legal track inc run exits clear).safe fr.state
    (fun _ mc => fr.order.subset (List.mem_append_left _ mc)) ord cross

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
