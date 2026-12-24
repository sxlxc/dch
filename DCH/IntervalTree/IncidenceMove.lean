module

public import DCH.IntervalTree.Incidence
import Mathlib.Tactic

/-! Constant-time retargeting and output-linear enumeration through the
two sets of intrusive links. The implementation receives addresses from
the relevant line or bucket record. -/

@[expose] public section
namespace DCH.IntervalTree.Incidence
open Cslib.Algorithms.Lean

theorem edge_head {u k : ℕ} {xs : List ℕ} {a b : Ref} (h : (a,b) ∈ edges k xs)
    (atRoot : a=.head u ∨ b=.head u) : k=u := by
  have ends := walk_members _ _ _ _ h
  rcases atRoot with rfl|rfl
  · simpa [eq_comm] using ends.1
  · simpa [eq_comm] using ends.2

theorem tail_starts_at_line (u : ℕ) (xs : List ℕ) (a b : Ref) (member : (a,b) ∈ (edges u xs).tail) : a ≠ .head u := by
  have aux (ys : List ℕ) (j : ℕ) (hit : (a,b) ∈ walk (.line j) (ys.map Ref.line++[.head u])) : a ≠ .head u := by
    induction ys generalizing j with
    | nil => have e : a = .line j := congrArg Prod.fst (List.mem_singleton.mp hit); simp [e]
    | cons y ys ih =>
      rcases List.mem_cons.mp hit with eq|rest
      · have e : a = .line j := congrArg Prod.fst eq; simp [e]
      · exact ih y rest
  cases xs with
  | nil => contradiction
  | cons j xs => exact aux xs j member

theorem first_edge (u : ℕ) (xs : List ℕ) :
    ∃ n, edges u xs = (.head u,n)::(edges u xs).tail ∧ ∀ i, edges u (i::xs) = (.head u,.line i)::(.line i,n)::(edges u xs).tail := by
  cases xs <;> exact ⟨_,rfl,fun _ => rfl⟩

theorem prepend_ok {m : Fields} {book : Book} (rep : Rep m book) (u i : ℕ) (fresh : m.owner i=none) :
    Rep (prepend m u i).ret (Function.update book u (i::book u)) ∧ (prepend m u i).time=10 := by
  have absent (b : ℕ) : i ∉ book b := fun hit => by have e := (rep.owns i b).mpr hit; rw [fresh] at e; contradiction
  obtain ⟨n,old,ins⟩ := first_edge u (book u)
  have atN := rep.linked u _ _ (old ▸ List.mem_cons_self)
  have ni : n≠.line i := fun h => absent u (edge_line (old ▸ List.mem_cons_self) (Or.inr h))
  refine ⟨⟨?_,?_,?_,?_⟩,rfl⟩
  · intro k; by_cases eq : k=u
    · subst k; simp [absent,rep.unique]
    · simpa [eq] using rep.unique k
  · intro j k
    by_cases me : j=i
    · subst j; by_cases here : k=u
      · subst k; simp [prepend]
      · simp [prepend,here,Ne.symm here,absent]
    · by_cases here : k=u
      · subst k; simp [prepend,me,rep.owns]
      · simp [prepend,me,here,rep.owns]
  · intro k; by_cases here : k=u <;> simp [prepend,here,rep.size]
  · intro k a b edge
    have unchanged (e : (a,b) ∈ edges k (book k)) (away : a≠.head u) :
        (prepend m u i).ret.next a=b ∧ (prepend m u i).ret.prev b=a := by
      obtain ⟨fw,bk⟩ := rep.linked k a b e
      have ai : a≠.line i := fun h => absent k (edge_line e (Or.inl h))
      have bi : b≠.line i := fun h => absent k (edge_line e (Or.inr h))
      have bn : b≠n := fun eq => away (bk.symm.trans (eq ▸ atN.2))
      simp [prepend,atN.1,away,ai,bi,bn,fw,bk]
    by_cases eq : k=u
    · subst k; rw [Function.update_self,ins] at edge
      rcases List.mem_cons.mp edge with eq|tail
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; simp [prepend]
      rcases List.mem_cons.mp tail with eq|part
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; simp [prepend,atN.1,ni]
      · exact unchanged (old ▸ List.mem_cons_of_mem _ part) (tail_starts_at_line _ _ _ _ part)
    · rw [Function.update_of_ne eq] at edge
      exact unchanged edge (fun h => eq (edge_head edge (Or.inl h)))

def removeBook (book : Book) (i : ℕ) : Option ℕ → Book
  | none => book
  | some old => Function.update book old ((book old).erase i)

def appendBook (book : Book) (i : ℕ) : Option ℕ → Book
  | none => book
  | some u => Function.update book u (i::book u)

def retarget (m : Fields) (i : ℕ) (dest : Option ℕ) : TimeM ℕ Fields :=
  let removed := unlink m i
  match dest with
  | none => ⟨removed.ret,removed.time+1⟩
  | some k => let z := prepend removed.ret k i; ⟨z.ret,removed.time+z.time+1⟩

theorem retarget_ok {m : Fields} {book : Book} (rep : Rep m book) (i : ℕ) (dest : Option ℕ) :
    let L := appendBook (removeBook book i (m.owner i)) i dest
    let z := retarget m i dest
    Rep z.ret L ∧ z.ret.owner = Function.update m.owner i dest ∧ z.time ≤ 20 := by
  let B := removeBook book i (m.owner i)
  let z := unlink m i
  have removed : Rep z.ret B ∧ z.ret.owner = Function.update m.owner i none ∧ z.time ≤ 9 := by
    cases eq : m.owner i with
    | none =>
      have same : Function.update m.owner i none = m.owner := by ext j; by_cases m : j=i <;> simp [m,eq]
      exact ⟨by simpa [z,B,unlink,removeBook,eq] using rep,by simp [z,unlink,eq,same],by simp [z,unlink,eq]⟩
    | some k =>
      have has := (rep.owns i k).mp eq
      obtain ⟨left,right,cut⟩ := List.append_of_mem has
      have ne (hm : i ∈ left) := (List.nodup_append.mp (cut ▸ rep.unique k)).2.2 _ hm _ List.mem_cons_self rfl
      have erased : (book k).erase i = left++right := by rw [cut,List.erase_append_right _ ne,List.erase_cons_head]
      have ⟨cert,time⟩ := unlink_ok rep i k eq left right cut
      exact ⟨by simpa [B,removeBook,eq,erased] using cert,by simp [z,unlink,eq],time.le⟩
  have fresh : z.ret.owner i=none := by rw [removed.2.1,Function.update_self]
  cases dest with
  | none => exact ⟨removed.1,removed.2.1,by change z.time+1 ≤ 20; have := removed.2.2; omega⟩
  | some k =>
    have ⟨r,time⟩ := prepend_ok removed.1 k i fresh
    exact ⟨r,by simp [retarget,prepend,show (unlink m i).ret.owner = _ from removed.2.1],by
      change z.time+(prepend z.ret k i).time+1 ≤ 20; have := removed.2.2; omega⟩

def scan (m : Fields) : ℕ → Ref → TimeM ℕ (List ℕ)
  | 0,_ => ⟨[],1⟩
  | fuel+1,r => match m.next r with
    | .head _ => ⟨[],1⟩
    | .line i => let z := scan m fuel (.line i); ⟨i::z.ret,z.time+2⟩

def enumerate (m : Fields) (u : ℕ) := scan m (m.count u) (.head u)

theorem enumerate_ok {m : Fields} {book : Book} (rep : Rep m book) (u : ℕ) :
    (enumerate m u).ret = book u ∧ (enumerate m u).time = 2*(book u).length+1 := by
  have loop (xs : List ℕ) (start : Ref) (valid : ∀ a b, (a,b) ∈ walk start (xs.map Ref.line ++ [.head u]) → m.next a=b) :
      (scan m xs.length start).ret = xs ∧ (scan m xs.length start).time=2*xs.length+1 := by
    induction xs generalizing start with
    | nil => exact ⟨rfl,rfl⟩
    | cons i xs ih =>
      have first := valid _ _ List.mem_cons_self
      obtain ⟨val,time⟩ := ih (.line i) (fun a b h => valid a b (List.mem_cons_of_mem _ h))
      simp [scan,first,val,time]; omega
  unfold enumerate; rw [rep.size]; exact loop _ _ (fun a b edge => (rep.linked u a b edge).1)

end DCH.IntervalTree.Incidence
