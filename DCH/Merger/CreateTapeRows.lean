module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateTapeProgram
public import DCH.Merger.CreateWindowReplay
import Mathlib.Tactic

/-! The local program writes exactly the open interval of the renewed clipped chain. Neither the old hidden runs nor the global new chain are traversed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

open ShortcutGuardScan (CutHits)
variable {o : Result × List CutGuard} {p q z : Point} {parts : List (List Point)}

open ApplyShortcuts (facePoint extent_end)
open Tape

theorem Renewed.newWindow (result : Renewed Z E gs l mid r o)
    (plan : MarkerSchedule Z a b E gs) (w : Window a b l mid r) :
    Window a b l o.2 r := by
  refine ⟨w.before,?_,w.after_⟩
  intro h mh
  rcases result.localRun.location result.writes plan mh with m|within
  · exact w.meets h m
  · exact ⟨(within (show h.lo∈Icc h.lo h.hi from ⟨le_rfl,h.width⟩)).2.le,
      (within (show h.hi∈Icc h.lo h.hi from ⟨h.width,le_rfl⟩)).1.le⟩

theorem at_face (idx : Extents T K old)
    (sep : (K : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (mg : g∈old) (tip : p∈tips g) : p∈ClippedChain T K := by
  have live := (idx.members _).mpr ⟨g,mg,rfl⟩
  obtain ⟨y,m,rfl⟩ := tip_iff.mp tip
  exact extent_end (fun _ mp => (mem_clippedRegion.mp mp).2 _ live)
    ((g.cut.extent_survives live sep).trans (idx.geometry g mg)) g.width m

theorem face_iff (idx : Extents T K old)
    (sep : (K : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (mg : g∈old) (alive : p∈ClippedChain T K) (hit : CutHits g p) : p∈tips g := by
  have live := (idx.members _).mpr ⟨g,mg,rfl⟩
  have on : p.1=g.lo ∨ p.1=g.hi := by
    by_contra! miss
    have left : g.lo∈g.cut.extent (upperClosure T) := by rw [idx.geometry _ mg];exact ⟨le_rfl,g.width⟩
    have right : g.hi∈g.cut.extent (upperClosure T) := by rw [idx.geometry _ mg];exact ⟨g.width,le_rfl⟩
    exact g.cut.no_vertex_between live sep alive left right (lt_of_le_of_ne hit.1 miss.1.symm)
      (lt_of_le_of_ne hit.2 miss.2)
  have actual : facePoint g.cut p.1∈tips g := tip_iff.mpr ⟨_,on,rfl⟩
  have v := at_face idx sep mg actual
  have source : ClippedChain T K=upperVertices (discretize T K) := by
    rw [upperVertices,discretize_exact];rfl
  rw [source] at v alive
  exact upperVertex_x_injective v alive rfl ▸ actual

theorem Tape.clear_iff (w : Window a b l mid r) (idx : Extents T K (l++mid++r))
    (inside : p.1∈Ioo a b) (clear : ∀g∈mid,¬CutHits g p) :
    p∈ClippedChain T K ↔ p∈upperVertices T := by
  have strict (base : p∈upperClosure T) (k) (mk : k∈K) : p.2<k.height p.1 := by
    by_contra! high
    obtain ⟨g,mg,rfl⟩ := (idx.members _).mp mk
    obtain ⟨y,le,mem⟩ := base
    have hit : p.1∈Icc g.lo g.hi := by
      rw [←idx.geometry _ mg]
      exact ⟨y,high.trans le,mem⟩
    exact clear _ (w.member mg (Ioo_subset_Icc_self inside) hit) hit
  constructor
  · exact fun h => extreme_of_strict_cuts (convex_upperClosure T) h (strict h.1.1)
  · intro v
    exact ⟨mem_clippedRegion.mpr ⟨v.1,fun k mk => (strict v.1 _ mk).le⟩,
      fun _ va _ vb => v.2 va.1 vb.1⟩

theorem Renewed.built (result : Renewed Z E gs l mid r o) (plan : MarkerSchedule Z a b E gs)
    (w : Window a b l mid r) (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (cover : CoversCuts T H a b Z) (samples : Samples T a b (l++mid++r) blocks) :
    let out := build a b blocks o.2
    out.ret=interiorRows a b (UpperChain (discretize T (wings l r ∪ o.1.family))) ∧
    out.ret.length≤3*blocks.length+2*o.2.length ∧
    out.time≤152*blocks.length+104*o.2.length+14 := by
  have sampled := fun {v} (inside : Prod.fst (v : Point)∈Ioo a b) =>
    result.sampled plan index sep cover samples inside
  obtain ⟨parts,fit,ord,real⟩ := samples
  obtain ⟨sort,mem,sz,paid⟩ := build_spec a b fit ord result.localRun.index.order
  let K := wings l r ∪ o.1.family
  have other : Sorted (interiorRows a b (UpperChain (discretize T K))) :=
    (upperChain_increasing _).filter _
  have w' := result.newWindow plan w
  have sub := (Window.sub l o.2 r).subset
  have hits (v) : v∈(build a b blocks o.2).ret ↔ v∈interiorRows a b (UpperChain (discretize T K)) := by
    rw [mem,interiorRows,List.mem_filter,decide_eq_true_iff,@and_comm (v∈UpperChain _) _,mem_upperChain]
    have eq : upperVertices (discretize T K)=ClippedChain T K := by rw [upperVertices,discretize_exact];rfl
    rw [eq]
    apply and_congr_right
    intro inside
    constructor
    · rintro (⟨m,free⟩|⟨g,mg,tip⟩)
      · exact (Tape.clear_iff w' result.index inside free).mpr ((real _ inside).mp (fit.sublist.subset m))
      · exact at_face result.index result.separate (sub mg) tip
    · intro alive
      by_cases found : ∃g∈o.2,CutHits g v
      · obtain ⟨g,mg,hit⟩ := found
        exact Or.inr ⟨g,mg,face_iff result.index result.separate (sub mg) alive hit⟩
      · have free := fun g mg hit => found ⟨g,mg,hit⟩
        exact Or.inl ⟨sampled inside ((Tape.clear_iff w' result.index inside free).mp alive) alive,free⟩
  have nd {L} (s : Sorted L) : L.Nodup := s.imp (fun h e => h.ne (congrArg Prod.fst e))
  exact ⟨((List.perm_ext_iff_of_nodup (nd sort) (nd other)).mpr hits).eq_of_pairwise
    (fun _ _ _ _ h l => (h.asymm l).elim) sort other,sz,paid⟩

end CreateShortcuts

end DCH.Merger
