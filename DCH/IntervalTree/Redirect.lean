module

public import DCH.IntervalTree.AddressLCA
import Mathlib.Tactic

/-! Elementary steps of the three-way update of canonical addresses.
An old interval inside one surviving child stays there. If it spanned
children of the splitting node, only the old node, its sibling and its
parent can be the new canonical address. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Cslib.Algorithms.Lean Set

def Event.apply (e : Event) (a b : ℝ) (u : ℕ) := if u=e.old then e.dest a b else u

def redirect (a b : ℝ) (es : List Event) (u : ℕ) := es.foldr (fun e v => e.apply a b v) u

theorem redirect_other {a b : ℝ} {u : ℕ} (es : List Event) (unseen : u ∉ es.map Event.old) : redirect a b es u = u := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ne : u ≠ e.old := fun h => unseen (h ▸ List.mem_cons_self)
    have out : u ∉ es.map Event.old := fun h => unseen (List.mem_cons_of_mem _ h)
    change e.apply a b (redirect a b es u) = u
    simp [ih out,Event.apply,ne]

theorem event_scope (g : ℕ) (x : ℝ) (parent fresh : ℕ) (h : ℕ) (t : Tree h) :
    ∀ u ∈ (grow g x parent fresh h t).ret.events.map Event.old, u ∈ labels h t := by
  induction h generalizing parent fresh with
  | zero => by_cases e : x=t.2 <;> by_cases v : x<t.2 <;> simp [grow,e,v]
  | succ h ih =>
    let c := (Directory.seek x t.2.dir []).ret
    let z := (grow g x t.1 fresh h c.entry.data).ret
    let up := (t.2.repair g c (z.result.map (entry h))).ret
    have nested (u) (ev : u ∈ z.events.map Event.old) : u ∈ labels (h+1) t :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c.entry,focused h t x,ih _ _ c.entry.data u ev⟩)
    change ∀ u ∈ (attach t.1 parent z up).events.map Event.old, _
    cases up with
    | one => exact nested
    | two a b =>
      intro u hit
      rcases List.mem_cons.mp hit with rfl|child
      · exact List.mem_cons_self
      · exact nested _ child

def IsFresh (fresh h : ℕ) (t : Tree h) := (labels h t).Nodup ∧ ∀ i ∈ labels h t, i<fresh

theorem child_fresh {fresh h} (t : Tree (h+1)) (uniq : IsFresh fresh (h+1) t) (c : Child (Tree h)) (hc : c ∈ t.2.entries) :
    IsFresh fresh h c.data := by
  obtain ⟨nd,bound⟩ := uniq
  have sub := List.pairwise_flatMap.mp (List.nodup_cons.mp nd).2
  exact ⟨sub.1 c hc,fun u hu => bound _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hc,hu⟩))⟩

theorem forest_unique {g n h : ℕ} (hg : 2≤g) (t : Tree h) (wf : Valid g n h t)
    (parent fresh : ℕ) (ok : IsFresh fresh h t) (x : ℝ) :
    (forest h (grow g x parent fresh h t).ret.result).Nodup := by
  have ⟨_,cnt⟩ := identity hg t wf parent fresh x
  apply List.nodup_iff_count_le_one.mpr
  intro i; rw [cnt]
  by_cases lt : i<fresh
  · have miss : ¬fresh ≤ i := by omega
    simp [miss,List.nodup_iff_count_le_one.mp ok.1 i]
  · have off : i ∉ labels h t := fun hm => lt (ok.2 _ hm)
    rw [List.count_eq_zero.mpr off]; split_ifs <;> decide

theorem target_key {g n h} (t : Tree (h+1)) (vt : Valid g n (h+1) t) (x : ℝ) (inTree : x ∈ keys (h+1) t) :
    x ∈ keys h (Directory.seek x t.2.dir []).ret.entry.data := by
  rw [keys_succ] at inTree
  obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp inTree
  have find := shared_of_keys t vt x x le_rfl c hc mem mem
  rw [(Directory.seek_spec x t.2.dir []).1,(Directory.shared_lookup _ le_rfl find).1]; exact mem

theorem forest_keys {g n h} (hg : 2≤g) (t : Tree h) (vt : Valid g n h t) (x : ℝ) (parent fresh : ℕ) (a : ℝ) :
    a ∈ (grow g x parent fresh h t).ret.result.elems.flatMap (keys h) ↔ a=x ∨ a ∈ keys h t := by
  have eq := (get_correct hg t vt parent fresh x).membership a
  simpa [Growth.elems_map,List.flatMap_map,keys,Function.comp_def] using eq

theorem old_child_keys {g n h} (hg : 2≤g) (t : Tree (h+1)) (v : Valid g n (h+1) t) (x : ℝ) (fresh : ℕ)
    (a : ℝ) (known : a ∈ keys (h+1) t) :
    let c := (Directory.seek x t.2.dir []).ret.entry
    let rs := (grow g x t.1 fresh h c.data).ret.result
    a ∈ rs.elems.flatMap (keys h) ↔ a ∈ keys h c.data := by
  dsimp only
  rw [forest_keys hg _ (child_valid t v _ (focused h t x))]
  exact ⟨fun hit => hit.elim (fun e => e ▸ target_key _ v x (e ▸ known)) (fun s => s),Or.inr⟩

def ForestOwner (a b : ℝ) (h : ℕ) (v : Growth (Tree h)) (parent u : ℕ) :=
  (∃ q ∈ v.elems, Owner a b h q u) ∨
    (u=parent ∧ ∀ q ∈ v.elems, ¬Both a b h q)

theorem forest_valid {g n h} {x : ℝ} {src : Tree h} {out : Growth (Tree h)}
    (v : Cached.Correct g n h x (forget h src) (out.map (forget h))) (u : Tree h) (hu : u ∈ out.elems) :
    Valid g (if out.extra=0 then n else g) h u := by
  have m := v.valid _ (Growth.elems_map _ _ ▸ List.mem_map_of_mem hu)
  simpa [Valid] using m

theorem split_gap {g n h} {x : ℝ} {src l r : Tree h}
    (v : Cached.Correct g n h x (forget h src) ((Growth.two l r).map (forget h))) :
    (entry h l).hi < (entry h r).lo := by
  have gap := (List.pairwise_cons.mp v.spans).1 _ List.mem_cons_self
  change (Cached.entry h (forget h l)).hi < (Cached.entry h (forget h r)).lo at gap
  rw [←forget_entry,←forget_entry] at gap; exact gap

def landing {h} (parent old : ℕ) (batch : Batch h) (a b : ℝ) : Growth (Store (Tree h)) → ℕ
  | .one _ => old
  | .two l r => (⟨old,batch.fresh,parent,(l.dir.high+r.dir.low)/2,h+1⟩ : Event).dest a b

theorem split_local {g n h} (ord : a ≤ b) (t : Tree (h+1)) (both : Both a b (h+1) t) (x : ℝ)
    (parent : ℕ) (batch : Batch h) (out : Growth (Store (Tree h)))
    (formed : Cached.Correct g n (h+1) x (forget (h+1) t) ((attach t.1 parent batch out).result.map (forget (h+1))))
    (distinct : ∀ c ∈ out.elems.flatMap Store.entries, ¬Both a b h c.data) :
    let v := (attach t.1 parent batch out).result
    ForestOwner a b (h+1) v parent (landing parent t.1 batch a b out) := by
  let v := (attach t.1 parent batch out).result
  have inside (y : ℝ) (hy : y ∈ keys (h+1) t) : y ∈ v.elems.flatMap (keys (h+1)) := by
    unfold keys
    simpa only [v,Growth.elems_map,List.flatMap_map,Function.comp_def] using (formed.membership y).mpr (Or.inr hy)
  have al := inside a both.1
  have bl := inside b both.2
  cases out with
  | one q =>
    simp only [v,attach,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil] at al bl distinct
    exact .inl ⟨_,List.mem_cons_self,.localNode _ ⟨al,bl⟩ distinct⟩
  | two l r =>
    let left : Tree (h+1) := (t.1,l)
    let right : Tree (h+1) := (batch.fresh,r)
    have valid : Cached.Correct g n (h+1) x (forget (h+1) t) ((Growth.two left right).map (forget (h+1))) := formed
    have el := key_extrema left (forest_valid valid left List.mem_cons_self)
    have er := key_extrema right (forest_valid valid right (List.mem_cons_of_mem _ List.mem_cons_self))
    have gap := split_gap valid
    let cut := (l.dir.high+r.dir.low)/2
    have cutL : (entry (h+1) left).hi < cut := by change l.dir.high<r.dir.low at gap; change l.dir.high<(l.dir.high+r.dir.low)/2; linarith
    have cutR : cut < (entry (h+1) right).lo := by change l.dir.high<r.dir.low at gap; change (l.dir.high+r.dir.low)/2<r.dir.low; linarith
    have toLeft (y) (hit : y ∈ keys (h+1) left ∨ y ∈ keys (h+1) right) : y ∈ keys (h+1) left ↔ y<cut := by
      exact ⟨fun h => (el.bound _ h).2.trans_lt cutL,fun lt => hit.resolve_right (fun h => lt.not_ge (cutR.le.trans (er.bound _ h).1))⟩
    have toRight (y) (hit : y ∈ keys (h+1) left ∨ y ∈ keys (h+1) right) : y ∈ keys (h+1) right ↔ cut<y := by
      exact ⟨fun h => cutR.trans_le (er.bound _ h).1,fun lt => hit.resolve_left (fun h => lt.not_ge ((el.bound _ h).2.trans cutL.le))⟩
    have pair (y) (hit : y ∈ (Growth.two left right).elems.flatMap (keys (h+1))) : y ∈ keys (h+1) left ∨ y ∈ keys (h+1) right := by
      simpa [Growth.elems] using hit
    have ha := pair a al; have hb := pair b bl
    change ForestOwner a b (h+1) (.two left right) parent (if b<cut then t.1 else if cut<a then batch.fresh else parent)
    by_cases ll : b<cut
    · rw [ite_eq_left ll]; exact .inl ⟨left,List.mem_cons_self,.localNode _ ⟨(toLeft a ha).mpr (ord.trans_lt ll),(toLeft b hb).mpr ll⟩
          (fun c hc => distinct c (List.mem_flatMap.mpr ⟨l,List.mem_cons_self,hc⟩))⟩
    · rw [ite_eq_right ll]
      by_cases rr : cut<a
      · rw [ite_eq_left rr]; exact .inl ⟨right,List.mem_cons_of_mem _ List.mem_cons_self,
          .localNode _ ⟨(toRight a ha).mpr rr,(toRight b hb).mpr (rr.trans_le ord)⟩
          (fun c hc => distinct c (List.mem_flatMap.mpr ⟨r,List.mem_cons_of_mem _ List.mem_cons_self,hc⟩))⟩
      · rw [ite_eq_right rr]; refine .inr ⟨rfl,?_⟩
        intro q member fits; rcases List.mem_cons.mp member with rfl|one
        · exact ll ((toLeft _ hb).mp fits.2)
        · obtain rfl := List.mem_singleton.mp one; exact rr ((toRight _ ha).mp fits.1)

end DCH.IntervalTree.BTree.Addressed
