module

public import DCH.Merger.ShortcutGuardScan
public import DCH.Merger.RenewedSpacing
import Mathlib.Tactic

/-! Create Shortcuts with moving old cuts. A forward scan of marker columns
protects the old extents they hit. A second scan removes protected columns
from the input stream, then the marker-gap scan creates the new chords. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.CreateShortcuts
open Set Overlay MarkerGap
open ShortcutGuardScan (Ordered Increasing CutHits)
open scoped Classical

structure Extents (T : Finset Point) (H : Finset Shortcut) (G : List CutGuard) : Prop where
  order : Ordered G
  members : ∀k,k∈H ↔ ∃g∈G,g.cut=k
  geometry : ∀g∈G,g.cut.extent (upperClosure T)=Icc g.lo g.hi

structure Result where
  saved : List CutGuard
  newCuts : List Shortcut
  cost : ℕ

def Result.family (o : Result) := (o.saved.map CutGuard.cut).toFinset ∪ o.newCuts.toFinset

def create (G : List CutGuard) (markers vertices : List Point) (gaps : List (ℝ×ℝ)) : Result :=
  let linked := ShortcutGuardScan.scan G markers
  let uncovered := ShortcutGuardScan.scan linked.hit vertices
  let fresh := MarkerGap.scan gaps uncovered.free
  ⟨linked.hit,fresh.1,linked.cost+uncovered.cost+fresh.2+1⟩

structure Sources {S T H} (o : Result) (G : List CutGuard) (gaps : List (MarkerGap S T H)) (E : Finset Point) : Prop where
  sub : o.saved.Sublist G
  kept : ∀k,k∈guarded T H E ↔ ∃g∈o.saved,g.cut=k
  chords : ∀k,k∈o.newCuts ↔ ∃m∈gaps,m.guardedCut (guarded T H E)=some k
  order : o.newCuts.Pairwise (fun a b => a.right.1<b.left.1)

def Four (T : Finset Point) (H : Finset Shortcut) (E : Finset Point) :=
  ∀ a∈ClippedChain T H,∀ b∈ClippedChain T H,∀ c∈ClippedChain T H,∀ d∈ClippedChain T H,∀ e∈ClippedChain T H,
    a.1<b.1 → b.1<c.1 → c.1<d.1 → d.1<e.1 →
    (∃ l∈E,l.1≤a.1) → (∃ r∈E,e.1≤r.1) → ∃ q∈E,q.1∈Icc a.1 e.1

def eligibleAt {S T H} (gap : MarkerGap S T H) (saved : Finset Shortcut) (p : Point) :=
  decide (p.1∈gap.slab ∧ ∀k∈saved,p.1∉k.extent (upperClosure T))

private theorem ordered_equal {L R : List Point} (ll : L.Pairwise (fun p q => p.1<q.1))
    (rr : R.Pairwise (fun p q => p.1<q.1)) (same : ∀p,p∈L ↔ p∈R) : L=R := by
  have uniq {V : List Point} (s : V.Pairwise (fun p q => p.1<q.1)) := s.imp (fun {a b} l (e : a=b) => l.ne (congrArg Prod.fst e))
  exact ((List.perm_ext_iff_of_nodup (uniq ll) (uniq rr)).mpr same).eq_of_pairwise (fun _ _ _ _ l r => (l.asymm r).elim) ll rr

theorem eligible_window {S T H} (m : MarkerGap S T H) (R : Finset Shortcut) (vertices : List Point)
    (sorted : vertices.Pairwise (fun p q => p.1<q.1)) (window : ∀p,p.1∈m.slab → (p∈vertices ↔ p∈upperVertices T)) :
    vertices.filter (eligibleAt m R)=m.eligible R := by
  apply ordered_equal (sorted.filter _) (((upperChain_increasing T).filter _).filter _)
  intro p;change p∈vertices.filter (eligibleAt m R) ↔ p∈m.eligible R
  simp only [eligible,eligibleAt,List.mem_filter,decide_eq_true_eq,mem_vertices]
  grind [window p]

theorem create_by_runs {S T : Finset Point} {H : Finset Shortcut} (G : List CutGuard)
    (markers vertices : List Point) (gaps : List (MarkerGap S T H)) (stored : Extents T H G)
    (sequence : Increasing markers) (sorted : vertices.Pairwise (fun p q => p.1<q.1))
    (ordered : gaps.Pairwise (fun l r => l.hi.1≤r.lo.1)) (width : ∀m∈gaps,m.lo.1≤m.hi.1)
    (runs : ∀m∈gaps,cutRun (vertices.filter (eligibleAt m (guarded T H markers.toFinset)))=m.guardedCut (guarded T H markers.toFinset))
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (separate : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (outside : ∀m∈gaps,∀q∈markers,q.1∉m.slab) :
    let o := create G markers vertices (gaps.map fun m => (m.lo.1,m.hi.1))
    let E := markers.toFinset
    o.family=renewed gaps.toFinset E ∧
    (∀ k∈o.family,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
    (o.family : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)) ∧
    (∀p∈E,p∈frontier (clippedRegion (upperClosure T) H) → p∈frontier (clippedRegion (upperClosure T) o.family)) ∧
    (Covers gaps.toFinset E → Four T o.family E) ∧
    o.cost≤2*markers.length+4*vertices.length+6*G.length+3*gaps.length+3 ∧ Sources o G gaps E := by
  let E := markers.toFinset
  let X := gaps.map (fun m => (m.lo.1,m.hi.1))
  let saved := ShortcutGuardScan.scan G markers
  let free := ShortcutGuardScan.scan saved.hit vertices
  let out := create G markers vertices X
  have ⟨sub,_,linked,_⟩ := ShortcutGuardScan.spec G markers stored.order sequence
  have protected_ (k : Shortcut) : k∈guarded T H E ↔ ∃g∈saved.hit,g.cut=k := by
    constructor
    · intro hk;obtain ⟨orig,p,hp,inside⟩ := Finset.mem_filter.mp hk
      obtain ⟨g,mg,rfl⟩ := (stored.members k).mp orig
      exact ⟨g,(linked g).mpr ⟨mg,p,List.mem_toFinset.mp hp,(show p.1∈Icc g.lo g.hi from stored.geometry g mg ▸ inside)⟩,rfl⟩
    · rintro ⟨g,mg,rfl⟩
      obtain ⟨gIn,p,pIn,at_⟩ := (linked g).mp mg
      exact Finset.mem_filter.mpr ⟨(stored.members _).mpr ⟨g,gIn,rfl⟩,p,List.mem_toFinset.mpr pIn,stored.geometry g gIn ▸ at_⟩
  have ⟨_,subV,_,outsideGuards⟩ := ShortcutGuardScan.spec saved.hit vertices (stored.order.sublist sub) (sorted.imp (fun lt => lt.le))
  have guardMem (p : Point) : p∈free.free ↔ p∈vertices ∧ ∀k∈guarded T H E,p.1∉k.extent (upperClosure T) := by
    rw [outsideGuards];apply and_congr_right;intro _
    constructor
    · intro clear k mem hit
      obtain ⟨g,mg,rfl⟩ := (protected_ k).mp mem
      exact clear g mg ((show p.1∈Icc g.lo g.hi from stored.geometry g (sub.subset mg) ▸ hit))
    · intro clear g mg hit
      exact clear g.cut ((protected_ _).mpr ⟨g,mg,rfl⟩) (stored.geometry g (sub.subset mg) ▸ hit)
  have selected (m : MarkerGap S T H) (mg : m∈gaps) :
      cutRun (free.free.filter (band (m.lo.1,m.hi.1)))=m.guardedCut (guarded T H E) := by
    rw [←runs m mg]
    apply congrArg cutRun
    apply ordered_equal ((sorted.sublist subV).filter _) (sorted.filter _)
    intro p;change p∈free.free.filter (band (m.lo.1,m.hi.1)) ↔ p∈vertices.filter (eligibleAt m (guarded T H E))
    simp only [List.mem_filter,band,eligibleAt,decide_eq_true_eq,guardMem]
    change ((_ ∧ _) ∧ p.1∈m.slab) ↔ (_ ∧ p.1∈m.slab ∧ _)
    tauto
  have scanEq := MarkerGap.scan_eq X free.free (List.pairwise_map.mpr ordered) (fun g mem => by
    obtain ⟨m,mg,rfl⟩ := List.mem_map.mp mem;exact width m mg) (sorted.sublist subV)
  have eval : out.family=renewed gaps.toFinset E := by
    ext k;change k∈(saved.hit.map CutGuard.cut).toFinset∪(MarkerGap.scan X free.free).1.toFinset ↔ _
    rw [scanEq];simp only [Finset.mem_union,List.mem_toFinset,List.mem_map,List.mem_filterMap,renewed,Finset.mem_biUnion,Option.mem_toFinset,protected_,X]
    apply or_congr_right
    constructor
    · rintro ⟨_,⟨m,mg,rfl⟩,cut⟩;exact ⟨m,mg,by simpa only [←selected m mg,Option.mem_def] using cut⟩
    · rintro ⟨m,mg,cut⟩;exact ⟨_,⟨m,mg,rfl⟩,by simpa only [←selected m mg,Option.mem_def] using cut⟩
  have clear (m : MarkerGap S T H) (mg : m∈gaps.toFinset) (p : Point) (pm : p∈E) := outside m (List.mem_toFinset.mp mg) p (List.mem_toFinset.mp pm)
  have correct := renewed_valid gaps.toFinset E active separate (disjoint_of_ordered ordered) clear
  refine ⟨eval,eval ▸ correct.1,eval ▸ correct.2,fun p mem inside => eval ▸ renewed_frontier gaps.toFinset E clear mem inside,?_,?_,?_⟩
  · rw [eval];intro covers a va b vb c vc d vd e ve
    exact renewed_four_columns covers correct.2 clear va vb vc vd ve
  · have l := ShortcutGuardScan.cost G markers
    have r := ShortcutGuardScan.cost saved.hit vertices
    have f := MarkerGap.scan_linear X free.free
    change saved.cost≤_ at l
    change free.cost≤_ at r
    have ls : saved.hit.length≤G.length := sub.length_le
    have vs : free.free.length≤vertices.length := subV.length_le
    change saved.cost+free.cost+(MarkerGap.scan X free.free).2+1≤_
    rw [show X.length=gaps.length from List.length_map ..] at f
    omega
  · refine ⟨sub,protected_,?_,(scan_cut_endpoints X free.free (sorted.sublist subV)).2⟩
    intro k;change k∈(MarkerGap.scan X free.free).1 ↔ _
    rw [scanEq];simp only [X,List.mem_filterMap,List.mem_map]
    constructor
    · rintro ⟨_,⟨m,mg,rfl⟩,eq⟩;exact ⟨m,mg,(selected m mg).symm.trans eq⟩
    · rintro ⟨m,mg,eq⟩;exact ⟨_,⟨m,mg,rfl⟩,(selected m mg).trans eq⟩

theorem create_correct {S T : Finset Point} {H : Finset Shortcut} (G : List CutGuard)
    (markers vertices : List Point) (gaps : List (MarkerGap S T H)) (stored : Extents T H G)
    (sequence : Increasing markers) (sorted : vertices.Pairwise (fun p q => p.1<q.1))
    (ordered : gaps.Pairwise (fun l r => l.hi.1≤r.lo.1)) (width : ∀m∈gaps,m.lo.1≤m.hi.1)
    (window : ∀m∈gaps,∀p,p.1∈m.slab → (p∈vertices ↔ p∈upperVertices T))
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (separate : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (outside : ∀m∈gaps,∀q∈markers,q.1∉m.slab) :
    let o := create G markers vertices (gaps.map fun m => (m.lo.1,m.hi.1))
    let E := markers.toFinset
    o.family=renewed gaps.toFinset E ∧
    (∀ k∈o.family,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
    (o.family : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)) ∧
    (∀p∈E,p∈frontier (clippedRegion (upperClosure T) H) → p∈frontier (clippedRegion (upperClosure T) o.family)) ∧
    (Covers gaps.toFinset E → Four T o.family E) ∧
    o.cost≤2*markers.length+4*vertices.length+6*G.length+3*gaps.length+3 ∧ Sources o G gaps E := by
  apply create_by_runs G markers vertices gaps stored sequence sorted ordered width _ active separate outside
  intro m mg;exact congrArg cutRun (eligible_window m _ vertices sorted (window m mg))

end DCH.Merger.CreateShortcuts
