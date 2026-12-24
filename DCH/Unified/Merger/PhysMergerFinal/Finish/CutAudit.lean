module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutDeck
import Mathlib.Tactic

/-! Recover the untouched cut links from the actual edit. Archive
detachment preserves both cut-head fields of the shared root. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}


variable (post : PostSlab root I J K G u b flip p xs h f (low mid) owned ext x a lo hi rows l r)

theorem Fields.protected {P : Fin 10 → Prop} (j : Fin 10) (o : Option ℕ) (w : Word)
    (off : ¬P j) : Fields h (updField h o j w) i P := by
  intro r rd
  obtain ⟨_,lk,eq⟩ := read_update rd o j w
  refine ⟨_,lk,fun k hk => ?_⟩
  rw [eq,ite_eq_right (show ¬ (o = some i ∧ k = j) from fun m => off (m.2 ▸ hk))]

theorem repaired_matches (h : Heap) (root : ℕ) (cs : List Cut)
    (lo v hi : Loc) (vs : List Loc) :
    Matches h (Passage.complete h lo v hi vs) root cs := by
  unfold Passage.complete Passage.patch Passage.update repaired retarget
  have protect {i : ℕ} {P : Fin 10 → Prop} (m : ¬ P 8) (n : ¬ P 9)
      (a b c d : Option ℕ) (p q r s : Word) :
      Fields h (updField (updField (updField (updField h a 8 p) b 9 q) c 8 r) d 9 s) i P :=
    (((Fields.protected 8 _ _ m).trans (Fields.protected 9 _ _ n)).trans
      (Fields.protected 8 _ _ m)).trans (Fields.protected 9 _ _ n)
  exact ⟨protect (P:=heads) (by unfold heads; decide) (by unfold heads; decide) _ _ _ _ _ _ _ _,
    fun _ _ => protect (P:=body) (by unfold body; decide) (by unfold body; decide) _ _ _ _ _ _ _ _⟩

theorem old_fields (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (mc : c ∈ x.cuts d) : Fields base h c.addr body := by
  intro r rd
  have m : c.addr ∈ cutKeys x := List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩
  obtain ⟨_,lk,eq⟩ := ov.rows _ _ (live.cut_keep m rd)
  refine ⟨_,lk,fun j lt => (eq j).resolve_right ?_⟩
  rintro ⟨_,_,_,q,mq,addr,port⟩
  have no (d : Bool) (mode : SpineCore.Phase) (hit : q ∈ (jobs x d mode).map mode.patch) :
      False := by
    obtain ⟨e,y,rfl⟩ := List.mem_map.mp hit
    cases mode with
    | cut | lane =>
      simp only [Phase.patch] at port
      rcases port with e|e <;> rw [e] at lt <;> contradiction
    | site =>
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp y
      have mb : z ∈ x.both := by cases d <;> simp [Data.both,mz]
      have pos : (Phase.site.patch (siteEntry z)).addr ∈ x.both.flatMap SiteData.ids :=
        List.mem_flatMap.mpr ⟨z,mb,by cases e : z.owner <;> simp [Phase.patch,siteEntry,SiteData.ids,e]⟩
      rw [addr] at pos
      exact (archiveOff.old live.graph (List.mem_append_right _ m)).2 pos
  simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at mq
  rcases mq with n|n|n|n|n|n <;> exact no _ _ n

include post in
theorem original (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h) (d : Bool) :
    Matches base ext root (x.cuts d) := by
  constructor
  · intro r rd
    cases Option.some.inj (rd.symm.trans live.graph.header)
    refine ⟨_,post.exterior.header,?_⟩
    intro j m
    fin_cases j <;> first | rfl | simp [heads] at m
  intro c mc
  exact (old_fields live ov mc).trans (.of_eq (post.keep _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩))))

include post in
theorem flipped (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    {v z n : Row} (rd : FlipCells a ext v z n) (d : Bool) :
    Matches base (lowered ext x a lo hi v z n) root (x.cuts d) := by
  have m := original post live ov d
  refine ⟨m.1.trans (.of_eq ?_),fun c mc => (m.2 _ mc).trans
    (.of_eq (post.flip_preserves rd (List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩)))⟩
  have off := (List.nodup_cons.mp live.graph.unique).1
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have miss (i) (mem : i ∈ laneIds x) : root ≠ i := fun e =>
    off (List.mem_append_left _ (List.mem_append_left _ (e.symm ▸ mem)))
  rw [lowered,flipHeap,Finmap.lookup_insert_of_ne _ (miss _ (loc_key mp)),
    Finmap.lookup_insert_of_ne _ (miss _ (node_key mp)),
    Finmap.lookup_insert_of_ne _ (miss _ (cache_key mp))]

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
