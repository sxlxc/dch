module

public import DCH.Opaque.ListRep

/-! Code for splicing both lists. The node is in register 4. When
inserting, register 5 gives the predecessor, nil at the beginning. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine Neighbors
variable {R F : Type} {S L : Finset ℕ} {b d : Bool} {e : ℕ ↪ ℕ} {p q u : Phys R F}

theorem Unchanged.trans (h : Unchanged b p q) (k : Unchanged b q u) : Unchanged b p u :=
  ⟨k.keys.trans h.keys,fun r x y l m n => (k.regs r x y l m n).trans (h.regs r x y l m n),
   fun a f x y => (k.fields a f x y).trans (h.fields a f x y)⟩

namespace Splice

/-- For a backward link the sentinel stores the last node. For a forward
link it stores the first. -/
def endpoint (b d : Bool) := if d then last b else first b
def edge (b d : Bool) := if d then prev b else next b

def view (b d : Bool) (e : ℕ ↪ ℕ) (p : Phys R F) : Option ℕ → Word
  | none => p.reg (.tmp (endpoint b d))
  | some i => get p (e i) (.meta (edge b d))

theorem back (h : Links b S e p) {i : Option ℕ} (hi : Inside S i) :
    view b true e p i = ptr e (left S i) := by
  cases i with
  | none => exact h.last
  | some i => exact h.prev i (hi _ rfl)

theorem forward (h : Links b S e p) {i : Option ℕ} (hi : Inside S i) :
    view b false e p i = ptr e (right S i) := by
  cases i with
  | none => exact h.first
  | some i => exact h.next i (hi _ rfl)

theorem links (h₁ : ∀ i, Inside S i → view b true e p i = ptr e (left S i))
    (h₂ : ∀ i, Inside S i → view b false e p i = ptr e (right S i)) : Links b S e p :=
  ⟨h₂ _ inside_none,h₁ _ inside_none,fun _ hi => h₁ _ (inside_some.mpr hi),
    fun _ hi => h₂ _ (inside_some.mpr hi)⟩

variable [DecidableEq R] [DecidableEq F]

def load (b d : Bool) (src dst : Scratch) : Code R F :=
  .eq (.tmp src) (.tmp 8) (.copy (.tmp (endpoint b d)) (.tmp dst))
    (.read (.tmp src) (.meta (edge b d)) (.tmp dst))

def patch (b d : Bool) (dst src : Scratch) : Code R F :=
  .eq (.tmp dst) (.tmp 8) (.copy (.tmp src) (.tmp (endpoint b d)))
    (.write (.tmp dst) (.meta (edge b d)) (.tmp src))

def Valid (e : ℕ ↪ ℕ) (p : Phys R F) (i : Option ℕ) := ∀ a, i = some a → e a ∈ p.heap.keys

variable {dst src : Scratch} {i : Option ℕ}

theorem load_wp (b d : Bool) (src dst : Scratch) (inHeap : Valid e p i)
    (addr : p.reg (.tmp src) = ptr e i) (zero : p.reg (.tmp 8) = .nil)
    {post : Phys R F → Prop} (done : post (p.put (.tmp dst) (view b d e p i))) :
    (load b d src dst).WP p post := by
  rw [load,Block.WP,addr,zero]
  cases i with
  | none => exact done
  | some a =>
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (inHeap a rfl))
    rw [ite_eq_right (by simp [ptr])]
    refine ⟨_,_,addr,rd,?_⟩
    simpa only [view,get,rd,Option.getD_some] using done

def Fixed (p q : Phys R F) : Prop := ∀ j : Scratch, 4 ≤ j → q.reg (.tmp j) = p.reg (.tmp j)

private theorem endpoint_lt (b d : Bool) : endpoint b d < 4 := by cases b <;> cases d <;> decide
private theorem endpoint_ne (b d : Bool) : endpoint b (!d) ≠ endpoint b d := by
  cases b <;> cases d <;> decide
private theorem edge_ne (b d : Bool) : edge b (!d) ≠ edge b d := by cases b <;> cases d <;> decide

theorem patch_wp (b d : Bool) (dst src : Scratch) (inHeap : Valid e p i)
    (addr : p.reg (.tmp dst) = ptr e i) (zero : p.reg (.tmp 8) = .nil) :
    (patch b d dst src).WP p (fun q => Unchanged b p q ∧ Fixed p q ∧
      (∀ j, view b d e q j = if j = i then p.reg (.tmp src) else view b d e p j) ∧
      (∀ j, view b (!d) e q j = view b (!d) e p j)) := by
  rw [patch,Block.WP,addr,zero]
  cases i with
  | none =>
    rw [ite_eq_left (by rfl),Block.WP]
    refine ⟨⟨rfl,?_,fun _ _ _ _ => rfl⟩,?_,?_,?_⟩
    · intro r nf nl _ _ _
      exact Function.update_of_ne (by cases d; exact nf; exact nl) ..
    · intro r hr
      apply Function.update_of_ne; intro bad; exact (not_lt.mpr hr) (by rw [Reg.tmp.inj bad]; exact endpoint_lt _ _)
    · intro j
      cases j with
      | none => exact Function.update_self ..
      | some => simp [view,Mem.put,get]
    · intro j
      cases j with
      | none => exact Function.update_of_ne (fun eq => endpoint_ne _ _ (Reg.tmp.inj eq)) ..
      | some => rfl
  | some a =>
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (inHeap a rfl))
    rw [ite_eq_right (by simp [ptr]),Block.WP]
    refine ⟨_,_,addr,rd,⟨?_,fun _ _ _ _ _ _ => rfl,?_⟩,fun _ _ => rfl,?_,?_⟩
    · ext j
      simp only [Finmap.mem_keys,Finmap.mem_insert]
      exact or_iff_right_of_imp (by rintro rfl; exact Finmap.mem_of_lookup_eq_some rd)
    · intro x f np nn
      by_cases eq : x = e a
      · have ne : f ≠ .meta (edge b d) := by cases d; exact nn; exact np
        subst x; simp [get,rd,Function.update_of_ne ne]
      · simp [get,Finmap.lookup_insert_of_ne _ eq]
    · intro j
      cases j with
      | none => rfl
      | some x =>
        by_cases eq : x = a
        · subst x; simp [view,get]
        · simp [view,get,eq,Finmap.lookup_insert_of_ne _ (e.injective.ne eq)]
    · intro j
      cases j with
      | none => rfl
      | some x =>
        by_cases eq : x = a
        · have ne : (Field.meta (F := F) (edge b (!d))) ≠ .meta (edge b d) :=
            fun h => edge_ne b d (Field.meta.inj h)
          subst x; simp [view,get,rd,Function.update_of_ne ne]
        · simp [view,get,Finmap.lookup_insert_of_ne _ (e.injective.ne eq)]

def pair (b : Bool) (x y z w : Scratch) : Code R F :=
  .seq (patch b true x y) (patch b false z w)

theorem pair_wp (b : Bool) (x y z w : Scratch) (hz : 4 ≤ z) (hw : 4 ≤ w)
    {j : Option ℕ} (hi : Valid e p i) (hj : Valid e p j)
    (hx : p.reg (.tmp x) = ptr e i) (hz' : p.reg (.tmp z) = ptr e j)
    (zero : p.reg (.tmp 8) = .nil) :
    (pair b x y z w).WP p (fun q => Unchanged b p q ∧ Fixed p q ∧
      (∀ a, view b true e q a = if a = i then p.reg (.tmp y) else view b true e p a) ∧
      (∀ a, view b false e q a = if a = j then p.reg (.tmp w) else view b false e p a)) := by
  apply (patch_wp b true x y hi hx zero).mono
  rintro t ⟨same,fix,backward,keep⟩
  have valid : Valid e t j := fun a h => same.keys.symm ▸ hj a h
  apply (patch_wp b false z w valid ((fix _ hz).trans hz') ((fix _ (by decide)).trans zero)).mono
  rintro u ⟨same',fix',fwd,keep'⟩
  refine ⟨same.trans same',fun r hr => (fix' r hr).trans (fix r hr),
    fun a => (keep' a).trans (backward a),fun a => ?_⟩
  rw [fwd,fix w hw,show view b false e t a = _ from keep a]
  rfl

omit [DecidableEq F] in
theorem scratch {j : Scratch} (hj : j = 6 ∨ j = 7 ∨ j = 8) (v : Word) (h : Links b S e p) :
    Links b S e (p.put (.tmp j) v) ∧ Unchanged b p (p.put (.tmp j) v) := by
  have lo : 4 ≤ j := by rcases hj with rfl|rfl|rfl <;> decide
  have ne (d) : Reg.tmp (R := R) (endpoint b d) ≠ .tmp j := by
    intro bad; exact (not_lt.mpr lo) (by rw [← Reg.tmp.inj bad]; exact endpoint_lt _ _)
  refine ⟨h.congr (fun _ _ => rfl) (Function.update_of_ne (ne false) ..)
    (Function.update_of_ne (ne true) ..) (fun _ _ => rfl) (fun _ _ => rfl),
    rfl,fun r _ _ n m l => ?_,fun _ _ _ _ => rfl⟩
  exact Function.update_of_ne (by rcases hj with rfl|rfl|rfl;exact n;exact m;exact l) ..

omit [DecidableEq R] [DecidableEq F] in
theorem valid (inHeap : InHeap S e p) (hi : Inside S i) : Valid e p i :=
  fun a h => inHeap a (hi _ h)

theorem candidate_wp (h : Links b S e p) (heap : InHeap S e p) (sub : L ⊆ S)
    (l : p.reg (.tmp 5) = endPtr L e) (dst : Scratch) {post : Phys R F → Prop}
    (done : post ((p.put (.tmp 8) .nil).put (.tmp dst) (candPtr L S e))) :
    (Block.seq (.clear (.tmp 8)) (load b false 5 dst)).WP p post := by
  have m : Inside S (left L none) := fun a ha => sub ((left_spec L none).1 _ ha)
  have h' := (scratch (.inr (.inr rfl)) .nil h).1
  have address : (p.put (.tmp 8) .nil).reg (.tmp 5) = ptr e (left L none) :=
    by simpa [Mem.put,endPtr] using l
  apply load_wp b false 5 dst (valid (p := p.put (.tmp 8) .nil) heap m) address (by simp [Mem.put])
  rw [forward h' m]
  exact done

end Splice

open Splice

def candidate (b : Bool) : Code R F :=
  .seq (.clear (.tmp 8)) (load b false 5 4)

def unlink (b : Bool) : Code R F :=
  .seq (.clear (.tmp 8)) <|
  .seq (load b true 4 6) <|
  .seq (load b false 4 7) (pair b 7 6 6 7)

def link (b : Bool) : Code R F :=
  .seq (.seq (.clear (.tmp 8)) (load b false 5 7)) <|
  .seq (pair b 7 4 5 4) (pair b 4 5 4 7)

variable [DecidableEq R] [DecidableEq F] {i : ℕ}

theorem Links.candidate (h : Links b S e p) (heap : InHeap S e p) (sub : L ⊆ S)
    (l : p.reg (.tmp 5) = endPtr L e) :
    (Opaque.candidate b).WP p (fun q => q = (p.put (.tmp 8) .nil).put (.tmp 4) (candPtr L S e)) :=
  candidate_wp h heap sub l 4 rfl

theorem Links.link (h : Links b S e p) (heap : InHeap S e p) (sub : L ⊆ S)
    (id : i = L.sup Nat.succ) (fresh : i ∉ S) (live : e i ∈ p.heap.keys)
    (a : p.reg (.tmp 4) = .ptr (e i)) (l : p.reg (.tmp 5) = endPtr L e) :
    (Opaque.link b).WP p (fun q => Links b (insert i S) e q ∧ Unchanged b p q) := by
  apply candidate_wp h heap sub l 7
  let t := (p.put (.tmp 8) .nil).put (.tmp 7) (candPtr L S e)
  obtain ⟨h₁,s₁⟩ := scratch (.inr (.inr rfl)) .nil h
  obtain ⟨h₂,s₂⟩ := scratch (.inr (.inl rfl)) (candPtr L S e) h₁
  have ht : InHeap S e t := heap
  have zero : t.reg (.tmp 8) = .nil := by simp [t,Mem.put]
  have addr : t.reg (.tmp 4) = ptr e (some i) := by simp [t,Mem.put,a,ptr]
  have pre : t.reg (.tmp 5) = ptr e (left S (some i)) := by
    simp [t,Mem.put,l,endPtr,sup_left sub id]
  have post : t.reg (.tmp 7) = ptr e (right S (some i)) := by
    have eq := (splice S i fresh).right_eq (right_spec _ _).1
    rw [sup_left sub id] at eq
    simp [t,Mem.put,candPtr,eq]
  apply (pair_wp b 7 4 5 4 (by decide) (by decide) (valid ht (right_spec _ _).1)
    (valid ht (left_spec _ _).1) post pre zero).mono
  rintro u ⟨s₃,fix,pr,nx⟩
  have hv : Valid e u (some i) := by
    intro j eq
    cases eq
    rw [s₃.keys];exact live
  have addr' := (fix _ (by decide : (4 : Scratch) ≤ 4)).trans addr
  apply (pair_wp b 4 5 4 7 (by decide) (by decide) hv hv addr' addr'
    ((fix _ (by decide)).trans zero)).mono
  rintro q ⟨s₄,_,pr',nx'⟩
  refine ⟨?_,((s₁.trans s₂).trans s₃).trans s₄⟩
  have splitAt {j : Option ℕ} (hj : Inside (insert i S) j) (ne : j ≠ some i) : Inside S j := by
    intro x hx
    exact (Finset.mem_insert.mp (hj x hx)).resolve_left (by rintro rfl; exact ne hx)
  apply links
  · intro j hj
    rw [pr']
    by_cases eq : j = some i
    · subst j
      rw [ite_eq_left rfl,fix 5 (by decide),pre,← left_erase_self (insert i S) i,
        Finset.erase_insert fresh]
    · have old := splitAt hj eq
      rw [ite_eq_right eq,pr,addr,back h₂ old,left_insert S i j old]
      split <;> rfl
  · intro j hj
    rw [nx']
    by_cases eq : j = some i
    · subst j
      rw [ite_eq_left rfl,fix 7 (by decide),post,← right_erase_self (insert i S) i,
        Finset.erase_insert fresh]
    · have old := splitAt hj eq
      rw [ite_eq_right eq,nx,addr,forward h₂ old,right_insert S i j old]
      split <;> rfl

theorem Links.unlink (h : Links b S e p) (heap : InHeap S e p) (mem : i ∈ S)
    (a : p.reg (.tmp 4) = .ptr (e i)) :
    (Opaque.unlink b).WP p (fun q => Links b (S.erase i) e q ∧ Unchanged b p q) := by
  let t := p.put (.tmp 8) .nil
  have hi := inside_some.mpr mem
  obtain ⟨h₁,s₁⟩ := scratch (.inr (.inr rfl)) .nil h
  have addr : t.reg (.tmp 4) = ptr e (some i) := by simp [t,Mem.put,a,ptr]
  have ht : InHeap S e t := heap
  apply load_wp b true 4 6 (valid ht hi) addr (by simp [t,Mem.put])
  rw [back h₁ hi]
  let u := t.put (.tmp 6) (ptr e (left S (some i)))
  obtain ⟨h₂,s₂⟩ := scratch (.inl rfl) (ptr e (left S (some i))) h₁
  have addr' : u.reg (.tmp 4) = ptr e (some i) := by simp [u,t,Mem.put,a,ptr]
  have hu : InHeap S e u := heap
  apply load_wp b false 4 7 (valid hu hi) addr' (by simp [u,t,Mem.put])
  rw [forward h₂ hi]
  let v := u.put (.tmp 7) (ptr e (right S (some i)))
  obtain ⟨h₃,s₃⟩ := scratch (.inr (.inl rfl)) (ptr e (right S (some i))) h₂
  have hv : InHeap S e v := heap
  have pre : v.reg (.tmp 6) = ptr e (left S (some i)) := by simp [v,u,Mem.put]
  have post : v.reg (.tmp 7) = ptr e (right S (some i)) := by simp [v,Mem.put]
  apply (pair_wp b 7 6 6 7 (by decide) (by decide) (valid hv (right_spec _ _).1)
    (valid hv (left_spec _ _).1) post pre (by simp [v,u,t,Mem.put])).mono
  rintro q ⟨s₄,_,pr,nx⟩
  refine ⟨?_,((s₁.trans s₂).trans s₃).trans s₄⟩
  have old {j} (hj : Inside (S.erase i) j) : Inside S j :=
    fun x hx => Finset.mem_of_mem_erase (hj x hx)
  apply links
  · intro j hj
    rw [pr,pre,back h₃ (old hj),left_erase mem hj]
    split <;> rfl
  · intro j hj
    rw [nx,post,forward h₃ (old hj),right_erase mem hj]
    split <;> rfl

end DCH.Opaque
