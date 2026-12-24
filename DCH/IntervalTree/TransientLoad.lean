module

public import DCH.IntervalTree.SplitShape
import Mathlib.Tactic

/-! Canonical occupancy during a split cascade. For an address that
already existed before the insertion, arrivals from another node
straddle the sole child split that can promote an interval to it. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Sentinels Finset Parametric
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def encoded (c : Chunk) : Chunk := ⟨encodeRange c.range,c.lines⟩

theorem capture_count (cs : List Chunk) (ordered : cs.Pairwise Before) (wide : ∀ c ∈ cs,c.range.lo<c.range.hi) (x : ℝ)
    (allHit : ∀ c ∈ cs, encode c.range.lo ≤ x ∧ x ≤ encode c.range.hi) : cs.length ≤ 2 := by
  let es := cs.map encoded
  have order : es.Pairwise Before := by
    rw [List.pairwise_map]; exact ordered.imp fun {a b} hb => EReal.coe_le_coe_iff.mpr (strict.monotone hb)
  have pos (c) (mem : c ∈ es) : c.range.lo<c.range.hi := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem; exact EReal.coe_lt_coe_iff.mpr (strict (wide _ hk))
  have hitsAll (c) (mem : c ∈ es) : hits c x := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    exact ⟨EReal.coe_le_coe_iff.mpr (allHit k hk).1,EReal.coe_le_coe_iff.mpr (allHit k hk).2⟩
  have bound := at_most_two es order pos x
  rw [List.filter_eq_self.mpr (fun c hc => decide_eq_true (hitsAll c hc))] at bound
  simpa [es] using bound

theorem crossing_size {h} (s : State H) (point : ℕ → Point) (bs : Finset (Finset Point)) (parts : ∀ B,Maintained.Partition B h)
    (origin : s.Origin point bs parts) (inj : s.Inj point) (ids : Finset ℕ) (x : ℝ)
    (allHit : ∀ i ∈ ids, s.db.links.canonical.owner i≠none ∧ (s.bounds i).1 ≤ x ∧ x ≤ (s.bounds i).2) :
    ids.card ≤ bs.card*(2*(2*h)) := by
  let chosen B := (Maintained.pieces (parts B).chunks).filter fun c => decide (encode c.range.lo≤x ∧ x≤encode c.range.hi)
  have cap (B) : ((chosen B).toFinset.biUnion Chunk.lines).card ≤ 2*(2*h) := by
    have sub : (chosen B).Sublist (Maintained.pieces (parts B).chunks) := List.filter_sublist
    have v := Maintained.valid (parts B)
    have size := capture_count (chosen B) (v.1.sublist sub) (fun c hc => (v.2 c (sub.mem hc)).1) x
      (fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2)
    have weighted := Finset.sum_le_sum (s := (chosen B).toFinset) (fun c hc => ((v.2 c (sub.mem (List.mem_toFinset.mp hc))).2.1).le)
    simp only [sum_const,smul_eq_mul] at weighted
    exact (card_biUnion_le.trans weighted).trans (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans size))
  have sub : ids.image point ⊆ bs.biUnion (fun B => (chosen B).toFinset.biUnion Chunk.lines) := by
    rintro p mem; obtain ⟨i,hi,rfl⟩ := mem_image.mp mem; obtain ⟨held,cross⟩ := allHit i hi
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp held
    obtain ⟨B,hb,c,hc,line,eq⟩ := origin _ _ hu; rw [eq] at cross
    exact mem_biUnion.mpr ⟨_,hb,mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc,decide_eq_true cross⟩),line⟩⟩
  have same : (ids.image point).card=ids.card := card_image_of_injOn (fun a ha b hb eq => inj a b (allHit _ ha).1 (allHit _ hb).1 eq)
  have lim := (card_le_card sub).trans (card_biUnion_le.trans (Finset.sum_le_sum (fun b _ => cap b)))
  simpa [same] using lim

theorem existing_load {g h} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H)
    (tree : s.endpoints.Valid g) (valid : BucketMemory.Valid hp point s.db) (inj : s.Inj point)
    (bs : Finset (Finset Point)) (parts : ∀ B,Maintained.Partition B h) (origin : s.Origin point bs parts)
    (x : ℝ) (es : List Addressed.Event) (portion : es.Sublist (Addressed.add g x s.endpoints).ret.2)
    (u : ℕ) (prior : u<s.endpoints.fresh+1) :
    let t := (BucketMemory.splits hp point s.bounds s.db es).ret
    t.links.canonical.count u ≤ s.db.links.canonical.count u+bs.card*(2*(2*h)) := by
  let t := (BucketMemory.splits hp point s.bounds s.db es).ret
  have shape := Addressed.add_shape hg s.endpoints tree x
  have nodup := shape.parentUnique.sublist (portion.map _)
  have no : u ∉ es.map Addressed.Event.sibling := by
    rintro mem; obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem; exact prior.not_ge (shape.allocated e (portion.mem he))
  obtain ⟨v,assign,_⟩ := BucketMemory.splits_ok hp point s.bounds s.db valid es
  obtain ⟨_,before_⟩ := valid.1.2.1; obtain ⟨_,after_⟩ := v.1.2.1
  let newIds := Registry.occupants t.links.canonical u
  let oldIds := Registry.occupants s.db.links.canonical u
  have pre := Registry.occupants_ok before_ u
  have post := Registry.occupants_ok after_ u
  have cross (i) (hi : i ∈ newIds \ oldIds) : s.db.links.canonical.owner i≠none ∧
      ∃ e ∈ es, e.parent=u ∧ (s.bounds i).1≤e.cut ∧ e.cut≤(s.bounds i).2 := by
    obtain ⟨member,absent⟩ := mem_sdiff.mp hi
    have new := (post.2 i).mp member; rw [assign] at new
    cases c : s.db.links.canonical.owner i with
    | none => simp [BucketMemory.finalHome,c] at new
    | some k =>
      have dest : Addressed.redirect (s.bounds i).1 (s.bounds i).2 es k=u := by simpa [BucketMemory.finalHome,c] using new
      refine ⟨by simp,(Addressed.incoming es no dest).resolve_left (fun eq => absent ((pre.2 i).mpr (eq ▸ c)))⟩
  have extra : (newIds \ oldIds).card≤bs.card*(2*(2*h)) := by
    by_cases found : ∃ e ∈ es, e.parent=u
    · obtain ⟨e,he,where_⟩ := found
      apply crossing_size s point bs parts origin inj _ e.cut
      intro i hi; obtain ⟨owned,f,hf,addr,left,right⟩ := cross i hi
      obtain rfl : f=e := List.inj_on_of_nodup_map nodup hf he (addr.trans where_.symm)
      exact ⟨owned,left,right⟩
    · have empty : newIds \ oldIds=∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
        obtain ⟨_,e,he,addr,_⟩ := cross i hi; exact found ⟨e,he,addr⟩
      simp [empty]
  have count := card_sdiff_add_card_inter newIds oldIds
  have keep := card_le_card (inter_subset_right : newIds ∩ oldIds ⊆ oldIds)
  change t.links.canonical.count u ≤ _
  have n : newIds.card=t.links.canonical.count u := post.1
  have o : oldIds.card=s.db.links.canonical.count u := pre.1
  omega

end DCH.IntervalTree.Maintenance
