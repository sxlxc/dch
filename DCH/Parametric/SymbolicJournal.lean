module

public import DCH.Parametric.SymbolicComparison
public import DCH.Parametric.TicketUpdates

/-! Source-level endpoint journals for the symbolic arbitrary-time
heap. Every chunk contains the visible inputs of its actual primary
block, bracketed by the two exterior neighbors of its repaired window. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Tournament ChainTree Cslib.Algorithms.Lean
open scoped Classical
abbrev SCall := Sentinels.Symbolic.Call
abbrev SReport := Sentinels.Symbolic.Report

def symbolicReports (prev next : Option Point) (pcs : List Piece) :=
  (Sentinels.Symbolic.describe prev next (pcs.map Piece.points)).ret

def Promotion.symbolic (tag : Point→ℕ) (z : Promotion) : SCall := .publish (retiredHandles tag z) (symbolicReports none none z.issued.born)
def Added.symbolic {σ rep dep} (tag : Point→ℕ) (z : Added (σ:=σ) rep dep) : List SCall :=
  .publish [] (symbolicReports none none z.singleton.born)::z.joins.map (Promotion.symbolic tag)
def Removed.symbolic {σ rep dep} (tag : Point→ℕ) (z : Removed (σ:=σ) rep dep) : List SCall :=
  match z.patch with
  | none => [.erase (tag z.primary.point)]
  | some pat => [.publish (pat.retired.flatMap (fun c => c.points.map tag)) (symbolicReports pat.left pat.right pat.born),.erase (tag z.primary.point)]

theorem view_source {h} (v : View h) {S : Finset Point} (sub : v.lines⊆S) (ids : List ℕ) :
    Sentinels.Symbolic.Call.From S (.publish ids (symbolicReports none none (sequence v.tree))) := by
  intro r m
  let cs := content v.tree
  exact ⟨v.lines,sub,[],[],cs,by simpa only [List.nil_append,List.append_nil] using v.valid.1.symm,
    fun c mc => List.ne_nil_of_length_pos (v.valid.2 _ mc).1,m⟩

theorem CarryStages.source {σ rep h} {vs out : List (View h)} {bs : List (Birth (σ:=σ) rep)} {js : List Promotion}
    (st : CarryStages vs bs js out) {S : Finset Point} (sub : covered vs⊆S) (tag : Point→ℕ) :
    ∀ c ∈ js.map (Promotion.symbolic tag),c.From S := by
  induction st with
  | stop => simp
  | @join birth z births js final old frame fresh live same selected output rank prev issued tail ih =>
    have all_ := merged_covered old frame fresh same
    have sub' : covered (fresh::frame)⊆S := all_ ▸ sub
    intro c m;rcases List.mem_cons.mp m with rfl|m
    · unfold Promotion.symbolic;rw [issued];exact view_source fresh (fun _ h => sub' (mem_covered.mpr ⟨_,List.mem_cons_self,h⟩)) _
    · exact ih sub' c m

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D} {j : ℕ}

theorem Frame.add_source (f : Frame hs A j) (p : Point) (big : 256≤j) (room : f.epoch.count+1≤2^(j+1))
    (fresh : p∉f.epoch.lines) (tag : Point→ℕ) :
    ∀ c ∈ (f.add p big room fresh).data.symbolic tag,c.From (Insert.insert p f.epoch.lines) := by
  obtain ⟨seed,line,issued,st⟩ := add_stages f p big room fresh
  intro c m;rcases List.mem_cons.mp m with rfl|m
  · rw [issued];apply view_source;rw [line];exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  · apply st.source _ tag c m
    rw [covered_cons,frame_covered,line,Finset.singleton_union]

theorem patch_source (t : Tree) (B : Finset Point) (h base : ℕ) (pos : 0<h) (valid : Represents t B h)
    (p : Point) (present : p∈UpperChain B) (fresh : List Point) (exposed : fresh=JoinDelete.newlyVisible B (B.erase p))
    {S : Finset Point} (sub : B⊆S) (ids : List ℕ) :
    let patch := (update t base h p fresh).ret
    Sentinels.Symbolic.Call.From S (.publish ids (symbolicReports patch.left patch.right patch.born)) := by
  let patch := (update t base h p fresh).ret
  obtain ⟨after_,⟨L,R,_,newSeq,left,right⟩,_⟩ := update_ok t B h base pos valid p present fresh exposed
  let cs := patch.born.map Piece.points
  change sequence patch.tree=L++patch.born++R at newSeq
  have seq : UpperChain (B.erase p)=(L.flatMap Piece.points)++cs.flatten++R.flatMap Piece.points := by
    have eq := after_.1
    change (sequence patch.tree).flatMap Piece.points=_ at eq
    simpa [newSeq,cs,List.flatMap_append,List.flatMap_def] using eq.symm
  have nz (c) (m : c∈cs) : c≠[] := by
    apply List.ne_nil_of_length_pos
    apply (after_.2 c _).1
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (newSeq ▸ List.mem_append_left _ (List.mem_append_right _ ma))
  dsimp only
  intro r m
  refine ⟨_,(Finset.erase_subset ..).trans sub,L.flatMap Piece.points,R.flatMap Piece.points,cs,seq,nz,?_⟩
  change r∈(Sentinels.Symbolic.describe patch.left patch.right cs).ret at m
  change patch.left=_ at left;change patch.right=_ at right;rw [left,right] at m;exact m

theorem Frame.erase_source (f : Frame hs A j) (i : Address) (c : Cell (epochHeight j))
    (lookup : f.epoch.head.directory.cells i=some c) (alive : c.live=true) (big : 256≤j) (mon : Monotone D) (tag : Point→ℕ) :
    ∀ a ∈ (f.erase i c lookup alive big mon).data.symbolic tag,a.From f.epoch.lines := by
  let z := f.erase i c lookup alive big mon
  let old := f.store.view f.valid c.slot
  obtain ⟨rest,pre,_,_,_,_⟩ := erase_stages f i c lookup alive big mon
  have inside (q) (h : q∈old.lines) : q∈f.epoch.lines := by
    rw [←frame_covered f];exact mem_covered.mpr ⟨old,pre.mem_iff.mpr List.mem_cons_self,h⟩
  have origin := (remove_origin hs f.store (rankBudget j) f.epoch.valid.2.2 i z.data z.returned).2.2.1
  have outside (i : ℕ) : Sentinels.Symbolic.Call.From f.epoch.lines (.erase i) := by intro _ m;contradiction
  change ∀ a∈z.data.symbolic tag,_
  cases hit : z.data.primary.hit with
  | false =>
    have off : z.data.patch=none := by simpa only [hit,Bool.false_eq_true,ite_false] using origin
    simp only [Removed.symbolic,off,List.mem_singleton];rintro _ rfl;exact outside _
  | true =>
    let pat := (update old.tree f.fresh (rankBudget j) c.line z.data.primary.exposed).ret
    have found : z.data.patch=some pat := by
      change z.data.patch=some (update (f.store.chunks.get c.slot) f.store.fresh _ c.line z.data.primary.exposed).ret
      simpa only [hit,ite_true,z.slot,z.line] using origin
    simp only [Removed.symbolic,found,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact patch_source old.tree old.lines _ _ (Nat.add_pos_left (by decide) _) old.valid c.line (z.hit.mp hit) _ z.exposed inside _
    · exact outside _

end DCH.Parametric.Outer.Catalog
