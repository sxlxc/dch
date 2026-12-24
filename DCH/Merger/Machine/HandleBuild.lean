module

public import DCH.Merger.Machine.HandleStream
import Mathlib.Tactic

/-! Build the joint locator table by walking the two input lists once.
The table covers both source occurrences at every common coordinate,
including shared caller bases, with one distinct stable handle per point. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Alignment
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

private theorem Outcome.step (g : Group) (m : Memory) (xs ys : List Cell) (dir : ℕ) (n : Memory) (es : List Item)
    (tail : Outcome (moved g m dir xs ys) n xs ys dir es)
    (dis : g.shells.Disjoint (addresses xs ys))
    (away : ∀ v ∈ xs++ys, v.point≠g.primary.point)
    (live : ∀ a ∈ addresses xs ys, a ∈ m.heap.keys)
    (local_ : (⟨g,m.fresh⟩ : Item).Ok (moved g m dir xs ys).heap dir) :
    Outcome m n (g.before false xs) (g.before true ys) dir (⟨g,m.fresh⟩::es) := by
  let z := moved g m dir xs ys
  have eq : z.heap.keys=insert m.fresh m.heap.keys := by
    simp [z,moved,created,made,prepared,backlink_keys,insertKeys,Memory.set,Memory.fresh]
  have eff := g.effects m dir xs ys
  have both := g.split_shells xs ys
  have hd : m.fresh∉addresses xs ys := fun a => m.fresh_absent (live _ a)
  refine ⟨⟨eff.keys.trans tail.effect.keys,?_⟩,?_,?_,?_,?_,?_,?_,?_,tail.ready,?_⟩
  · intro a f w rd safe
    have s := safe.imp_left (fun h => fun (x : a∈g.shells++addresses xs ys) => h (both.mem_iff.mpr x))
    exact tail.effect.read _ _ _ (eff.read _ _ _ rd (s.imp_left (fun h he => h (List.mem_append_left _ he))))
      (s.imp_left (fun h he => h (List.mem_append_right _ he)))
  · simp only [List.filterMap_cons,tail.left]
    cases g <;> rfl
  · simp only [List.filterMap_cons,tail.right]
    cases g <;> rfl
  · simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,tail.points⟩
    intro mem
    obtain ⟨e,he,hp⟩ := List.mem_map.mp mem
    exact away _ (tail.primary_mem he) hp
  · simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,tail.handles⟩
    intro mem
    obtain ⟨e,he,addr⟩ := List.mem_map.mp mem
    exact tail.fresh e he (addr ▸ eq ▸ Finset.mem_insert_self ..)
  · intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact m.fresh_absent
    · exact fun m_ => tail.fresh e he (eff.keys m_)
  · intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact Item.copy local_ tail.effect hd (fun d q h => dis (g.in_shells d q h))
    · exact tail.ok e he
  · have inc : z.heap.keys.card=m.heap.keys.card+1 := by rw [eq,Finset.card_insert_of_notMem m.fresh_absent]
    change n.heap.keys.card=m.heap.keys.card+(es.length+1)
    have ts : n.heap.keys.card=z.heap.keys.card+es.length := tail.size
    omega

  · intro e he;rcases List.mem_cons.mp he with rfl|later
    · apply tail.effect.read _ _ _ _ (.inr (by decide))
      change FingerTree.Code.read (backlink (backlink _ _ _) _ _) m.fresh 5=some .nil
      iterate 2 rw [backlink_other _ _ _ _ _ (.inr (by decide))]
      simp [FingerTree.Code.read,handleRow,prepared,Memory.fresh,Function.update]
    · exact tail.clearIncoming e later

private theorem Outcome.changeStart {m u n : Memory} {xs ys dir es} (e : Outcome u n xs ys dir es) (eq : m.heap=u.heap) :
    Outcome m n xs ys dir es :=
  ⟨eq ▸ e.effect,e.left,e.right,e.points,e.handles,eq ▸ e.fresh,e.ok,eq ▸ e.size,e.ready,e.clearIncoming⟩

theorem build (xs ys : List Cell) (m : Memory) {dir : ℕ} (input : Input m xs ys dir)
    (cx : Chain m.heap 1 xs) (cy : Chain m.heap 1 ys) (ox : Increasing xs) (oy : Increasing ys)
    (distinct : (addresses xs ys).Nodup) :
    ∃ n es, Run 0 9 m n (27*(xs.length+ys.length)+11) (m.heap.keys.card+xs.length+ys.length) ∧ Outcome m n xs ys dir es := by
  generalize hsize : xs.length+ys.length=N
  induction N using Nat.strong_induction_on generalizing xs ys m with
  | h N ih =>
    obtain ⟨u,dispatch_,fixed_,ready⟩ := dispatch m input cx cy
    have lsrc : Chain u.heap 1 xs := fixed_ ▸ cx
    have rsrc : Chain u.heap 1 ys := fixed_ ▸ cy
    have step (g : Group) (as bs : List Cell) (left : xs=g.before false as) (right : ys=g.before true bs)
        (selected : choose xs ys=g.action) (agree : g.Agrees)
        (apart : ∀ v ∈ as++bs, v.point≠g.primary.point) :
        ∃ n es, Run 0 9 m n (27*N+11) (m.heap.keys.card+xs.length+ys.length) ∧ Outcome m n xs ys dir es := by
      subst xs ys
      let z := moved g u dir as bs
      obtain ⟨one,inp,keys,valid,back,par,mark⟩ := g.emit_run u as bs agree ready lsrc rsrc
      have eff := g.effects u dir as bs
      have order := g.split_shells as bs
      have nd := List.nodup_append.mp (order.nodup_iff.mp distinct)
      have smaller : as.length+bs.length<N := by
        cases g <;> simp [Group.before,Group.owners,Owners.atSide] at hsize <;> omega
      have ax := g.drop_chain false as lsrc
      have by_ := g.drop_chain true bs rsrc
      obtain ⟨n,es,end_,out⟩ := ih (as.length+bs.length) smaller as bs z inp (eff.chain ax) (eff.chain by_)
        (g.drop_order false as ox) (g.drop_order true bs oy) nd.2.1 rfl
      have live (a : ℕ) (ha : a∈addresses as bs) : a∈u.heap.keys := by
        rw [addresses,List.map_append] at ha
        exact (List.mem_append.mp ha).elim (ax.live a) (by_.live a)
      have post := Outcome.step g u as bs dir n es out (fun a ha hb => nd.2.2 a ha a hb rfl) apart live ⟨valid,back,par,mark⟩
      have hc : z.heap.keys.card=m.heap.keys.card+1 := by
        change (moved g u dir as bs).heap.keys.card=_
        rw [keys,Finset.card_insert_of_notMem u.fresh_absent,fixed_]
      rw [selected] at dispatch_
      exact ⟨n,_,((dispatch_.then_ one).then_ end_).weaken (by omega) (by rw [fixed_]; omega),post.changeStart fixed_.symm⟩
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        exact ⟨u,[],dispatch_.weaken (by omega) (by simp),⟨fixed_ ▸ Effect.identity _,rfl,rfl,by simp,by simp,by simp,by simp,by simp [fixed_],ready,by simp⟩⟩
      | cons q qs =>
        apply step (.right q) [] qs rfl rfl rfl trivial
        intro v hv he
        have lt := (List.pairwise_cons.mp oy).1 v (by simpa using hv)
        exact lt.ne (congrArg Prod.fst he).symm
    | cons p ps =>
      cases ys with
      | nil =>
        apply step (.left p) ps [] rfl rfl rfl trivial
        intro v hv he
        have lt := (List.pairwise_cons.mp ox).1 v (by simpa using hv)
        exact lt.ne (congrArg Prod.fst he).symm
      | cons q qs =>
        have px := (List.pairwise_cons.mp ox).1
        have qx := (List.pairwise_cons.mp oy).1
        by_cases eq : p.point=q.point
        · apply step (.both p q) ps qs rfl rfl (by simp [choose,eq,Group.action]) eq
          intro v hv he
          rcases List.mem_append.mp hv with h|h
          · exact (px v h).ne (congrArg Prod.fst he).symm
          · exact (qx v h).ne (congrArg Prod.fst (he.trans eq)).symm
        · by_cases first : q.point.1<p.point.1
          · apply step (.right q) (p::ps) qs rfl rfl (by simp [choose,eq,first,Group.action]) trivial
            intro v hv he
            rcases List.mem_append.mp hv with h|h
            · rcases List.mem_cons.mp h with rfl|h
              · exact eq he
              · exact (first.trans (px v h)).ne (congrArg Prod.fst he).symm
            · exact (qx v h).ne (congrArg Prod.fst he).symm
          · apply step (.left p) ps (q::qs) rfl rfl (by simp [choose,eq,first,Group.action]) trivial
            intro v hv he
            rcases List.mem_append.mp hv with h|h
            · exact (px v h).ne (congrArg Prod.fst he).symm
            · rcases List.mem_cons.mp h with rfl|h
              · exact eq he.symm
              · exact ((le_of_not_gt first).trans_lt (qx v h)).ne (congrArg Prod.fst he).symm

end DCH.Merger.Physical.SharedHandle.Alignment
