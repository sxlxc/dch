module

public import DCH.Merger.Machine.BridgeIncidentRows

/-! Remove a known event from its right-endpoint bucket. A bucket is short
by the geometric event incidence bound. The code needs just the owner
and event addresses, including when the event is at the tail. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.EventIndex
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

def predecessor (base : ℕ) : List ℕ → ℕ
  | [] => base
  | i :: is => predecessor i is

def unlink (idx : Index) (base : ℕ) (pre post : List ℕ) :=
  Function.update idx (predecessor base pre) (nextAt post .nil)

/-- Bypass the target stored in register 36 by writing its successor to
the current predecessor in register 30. -/
def bypassRow : WideCode := .seq (load 36 9 31) (.atom (.write 30 9 31))

/-- At most five rows can precede a specified incident event. -/
def seekRow : ℕ → WideCode
  | 0 => bypassRow
  | n+1 => .seq (load 30 9 31) (.branch (.equal 31 36) bypassRow
      (.seq (assign (.copy 31 30)) (seekRow n)))

private theorem predecessor_mem (base : ℕ) (pre : List ℕ) :
    predecessor base pre ∈ base :: pre := by
  induction pre generalizing base with
  | nil => exact List.mem_cons_self
  | cons a as ih => exact .tail _ (ih a)

private theorem unlink_follows {idx : Index} {base row : ℕ} {pre post : List ℕ}
    (chain : Follows idx (base :: (pre ++ row :: post))) (nd : (base :: (pre ++ row :: post)).Nodup) :
    Follows (unlink idx base pre post) (base :: (pre ++ post)) := by
  induction pre generalizing base with
  | nil =>
    refine ⟨Function.update_self ..,chain.2.2.copy ?_⟩
    intro i hi
    have ne : i ≠ base := by
      rintro rfl
      exact (List.nodup_cons.mp nd).1 (.tail _ hi)
    exact Function.update_of_ne ne ..
  | cons a as ih =>
    have mem := predecessor_mem a as
    have ne : base ≠ predecessor a as := by
      intro eq
      apply (List.nodup_cons.mp nd).1
      exact List.mem_append_left _ (eq ▸ mem)
    refine ⟨?_,ih chain.2 (List.nodup_cons.mp nd).2⟩
    change Function.update idx (predecessor a as) _ base = .ptr a
    rw [Function.update_of_ne ne]
    exact chain.1

private theorem bypass_exec (s : WideMem) {h idx base row post}
    (hp : s.heap = place h idx) (ptr : s.reg 30 = .ptr base) (target : s.reg 36 = .ptr row)
    (host : base ∈ h.keys) (live : row ∈ h.keys) (next : idx row = nextAt post .nil) :
    ∃ t, bypassRow.exec s = some t ∧ t.heap = place h (unlink idx base [] post) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → t.reg k = s.reg k := by
  let u := s.put 31 (idx row)
  have r : (load 36 9 31 : WideCode).exec s = some u := readIndex hp target live
  have w := writeIndex (s := u) (src := 31) hp (show u.reg 30 = .ptr base from ptr) host
  refine ⟨_,by simp only [bypassRow,Script.exec,r,Option.bind_some]; exact w,?_,?_⟩
  · simp [u,Store.put,unlink,predecessor,next]
  · intro k _ ne
    exact Function.update_of_ne ne ..

private theorem seek_exec (fuel : ℕ) {idx : Index} {h : Storage} {base row : ℕ} {pre post : List ℕ}
    (s : WideMem) (hp : s.heap = place h idx) (ptr : s.reg 30 = .ptr base) (target : s.reg 36 = .ptr row)
    (chain : Follows idx (base :: (pre ++ row :: post))) (room : pre.length ≤ fuel)
    (fresh : row ∉ pre) (live : ∀ i ∈ base :: (pre ++ row :: post), i ∈ h.keys) :
    ∃ t, (seekRow fuel).exec s = some t ∧ t.heap = place h (unlink idx base pre post) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → t.reg k = s.reg k := by
  induction fuel generalizing base pre s with
  | zero =>
    have nil := List.length_eq_zero_iff.mp (Nat.le_zero.mp room)
    subst pre
    exact bypass_exec s hp ptr target (live _ List.mem_cons_self)
      (live _ (.tail _ List.mem_cons_self)) chain.2.1
  | succ n ih =>
    cases pre with
    | nil =>
      let u := s.put 31 (.ptr row)
      have r : (load 30 9 31 : WideCode).exec s = some u := by
        have head : idx base = .ptr row := chain.1
        simpa only [u,head] using (readIndex (dst := 31) hp ptr (live _ List.mem_cons_self))
      obtain ⟨t,run,heap,regs⟩ := bypass_exec u hp ptr target (live _ List.mem_cons_self)
        (live _ (.tail _ List.mem_cons_self)) chain.2.1
      refine ⟨t,?_,heap,fun k a b => (regs k a b).trans (Function.update_of_ne b ..)⟩
      simp [seekRow,Script.exec,r,Comparison.target,show u.reg 31 = .ptr row by simp [u,Store.put],
        show u.reg 36 = .ptr row from target,run]
    | cons a as =>
      have ne : a ≠ row := fun eq => fresh (eq ▸ List.mem_cons_self)
      let u := s.put 31 (.ptr a)
      let v := u.put 30 (.ptr a)
      have r : (load 30 9 31 : WideCode).exec s = some u := by
        have head : idx base = .ptr a := chain.1
        simpa only [u,head] using (readIndex (dst := 31) hp ptr (live _ List.mem_cons_self))
      have cp : (assign (.copy 31 30) : WideCode).exec u = some v := by simp [v,u,Store.put,assign,Script.exec,Atom.exec,Assignment.eval]
      obtain ⟨t,run,heap,regs⟩ := ih v hp (show v.reg 30 = .ptr a by simp [v,Store.put]) target chain.2
        (by simpa using room) (fun z => fresh (.tail _ z)) (fun i z => live i (.tail _ z))
      refine ⟨t,?_,heap,fun k b c => (regs k b c).trans ((Function.update_of_ne b ..).trans (Function.update_of_ne c ..))⟩
      simp [seekRow,Script.exec,r,Comparison.target,show u.reg 31 = .ptr a by simp [u,Store.put],
        show u.reg 36 = .ptr row from target,ne,cp,run]

/-- A removal from a represented bucket changes precisely its predecessor
link. All original nine fields and every other bucket link are preserved. -/
theorem remove_row (s : WideMem) {idx : Index} {h : Storage} {base row : ℕ} {pre post : List ℕ}
    (hp : s.heap = place h idx) (ptr : s.reg 30 = .ptr base) (target : s.reg 36 = .ptr row)
    (chain : Follows idx (base :: (pre ++ row :: post))) (nd : (base :: (pre ++ row :: post)).Nodup)
    (cap : (pre ++ row :: post).length ≤ 6)
    (live : ∀ i ∈ base :: (pre ++ row :: post), i ∈ h.keys) :
    ∃ t, ((seekRow 5).code 5).Runs s t (seekRow 5).cost s.size ∧
      t.heap = place h (unlink idx base pre post) ∧
      Follows (unlink idx base pre post) (base :: (pre ++ post)) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → t.reg k = s.reg k := by
  obtain ⟨t,exec,heap,regs⟩ := seek_exec 5 s hp ptr target chain (by simp at cap; omega)
    (fun m => (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2 row m row List.mem_cons_self rfl) live
  exact ⟨t,(Script.sound _ 5 exec).1,heap,unlink_follows chain nd,regs⟩

/-- The dynamic index records exact membership at each represented handle.
Lists at distinct owners do not share rows. No particular list order is required. -/
structure Represents (h : Storage) (idx : Index) (owners : Finset ℕ) (rows : ℕ → Finset ℕ) : Prop where
  roots : ∀ a ∈ owners, a ∈ h.keys
  issued : ∀ a ∈ owners, ∀ i ∈ rows a, i ∈ h.keys ∧ i ∉ owners
  unique : ∀ a ∈ owners, ∀ b ∈ owners, ∀ i ∈ rows a, i ∈ rows b → a = b
  lists : ∀ a ∈ owners, ∃ xs : List ℕ, Follows idx (a :: xs) ∧ xs.Nodup ∧ xs.toFinset = rows a

/-- A single retired event can be detached in at most 28 instructions.
Membership and links at every other live owner survive. -/
theorem retire (s : WideMem) {idx : Index} {h : Storage} {owners : Finset ℕ} {rows : ℕ → Finset ℕ}
    (valid : Represents h idx owners rows) {a i : ℕ} (root : a ∈ owners) (event : i ∈ rows a)
    (cap : (rows a).card ≤ 6) (hp : s.heap = place h idx) (ptr : s.reg 30 = .ptr a) (target : s.reg 36 = .ptr i) :
    ∃ t idx', ((seekRow 5).code 5).Runs s t 28 s.size ∧ t.heap = place h idx' ∧
      Represents h idx' owners (Function.update rows a ((rows a).erase i)) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → t.reg k = s.reg k := by
  obtain ⟨xs,chain,nd,members⟩ := valid.lists a root
  have contains : i ∈ xs := List.mem_toFinset.mp (members ▸ event)
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem contains
  have inside {j} (hj : j ∈ pre ++ i :: post) : j ∈ rows a := members ▸ List.mem_toFinset.mpr hj
  have sep : a ∉ pre ++ i :: post := fun m => (valid.issued a root a (inside m)).2 root
  have bound : (pre ++ i :: post).length ≤ 6 := by
    rw [←members,List.toFinset_card_of_nodup nd] at cap
    exact cap
  obtain ⟨t,run,heap,links,regs⟩ := remove_row s hp ptr target chain (List.nodup_cons.mpr ⟨sep,nd⟩) bound
    (fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq ▸ valid.roots a root) (fun m => (valid.issued a root j (inside m)).1))
  let idx' := unlink idx a pre post
  let rs := Function.update rows a ((rows a).erase i)
  have sub (key : ℕ) : rs key ⊆ rows key := by
    by_cases e : key = a
    · subst key
      simpa [rs] using (Finset.erase_subset i (rows a))
    · simp [rs,Function.update_of_ne e]
  refine ⟨t,idx',run,heap,⟨valid.roots,fun b mb j mj => valid.issued b mb j (sub b mj),
    fun b mb c mc j jb jc => valid.unique b mb c mc j (sub b jb) (sub c jc),?_⟩,regs⟩
  intro b mb
  by_cases eq : b=a
  · subst b
    have subseq : (pre ++ post).Sublist (pre ++ i :: post) := (List.Sublist.cons _ (List.Sublist.refl post)).append_left pre
    refine ⟨pre ++ post,links,subseq.nodup nd,?_⟩
    have split := List.nodup_append.mp nd
    have before : i ∉ pre := fun m => split.2.2 _ m _ List.mem_cons_self rfl
    have after_ : i ∉ post := (List.nodup_cons.mp split.2.1).1
    ext j
    by_cases same : j=i
    · subst j; simp [before,after_]
    · simp [←members,same]
  · obtain ⟨ys,old,dis,bucket⟩ := valid.lists b mb
    refine ⟨ys,old.copy ?_,dis,by simpa [rs,Function.update_of_ne eq] using bucket⟩
    intro j hj
    have prev := predecessor_mem a pre
    have origin : predecessor a pre = a ∨ predecessor a pre ∈ rows a := by
      exact (List.mem_cons.mp prev).imp_right (fun h => inside (List.mem_append_left _ h))
    have side : j=b ∨ j ∈ rows b := (List.mem_cons.mp hj).imp_right (fun h => bucket ▸ List.mem_toFinset.mpr h)
    apply Function.update_of_ne
    intro collision
    rw [←collision] at origin
    rcases side with rfl | owned <;> rcases origin with rfl | there
    · exact eq rfl
    · exact (valid.issued a root _ there).2 mb
    · exact (valid.issued b mb _ owned).2 root
    · exact eq (valid.unique b mb a root _ owned there)

/-- Link an allocated event into its new owner's bucket. Register 36 is
the event row and register 30 is the final right-endpoint handle. -/
def linkRow : WideCode :=
  .seq (load 30 9 31) (.seq (.atom (.write 36 9 31)) (.atom (.write 30 9 36)))

theorem represents_attach {idx : Index} {h : Storage} {owners : Finset ℕ} {rows : ℕ → Finset ℕ}
    (valid : Represents h idx owners rows) {a i : ℕ} (root : a ∈ owners) (live : i ∈ h.keys)
    (privateRow : i ∉ owners) (outside : ∀ b ∈ owners, i ∉ rows b) :
    Represents h (attach idx i a) owners (Function.update rows a (insert i (rows a))) := by
  let rs := Function.update rows a (insert i (rows a))
  have classify {b j} (m : j ∈ rs b) : (j=i ∧ b=a) ∨ j ∈ rows b := by
    by_cases eq : b=a
    · subst b
      simpa [rs] using m
    · exact .inr (by simpa [rs,Function.update_of_ne eq] using m)
  refine ⟨valid.roots,?_,?_,?_⟩
  · intro b mb j mj
    rcases classify mj with ⟨rfl,rfl⟩ | old
    · exact ⟨live,privateRow⟩
    · exact valid.issued b mb j old
  · intro b mb c mc j jb jc
    rcases classify jb with ⟨rfl,rfl⟩ | old <;> rcases classify jc with ⟨eq,rfl⟩ | prior
    · rfl
    · exact (outside _ mc prior).elim
    · exact (outside _ mb (eq ▸ old)).elim
    · exact valid.unique b mb c mc j old prior
  · intro b mb
    obtain ⟨xs,old,nd,members⟩ := valid.lists b mb
    have others : Follows (attach idx i a) xs := old.2.copy (by
      intro j hj
      have stored : j ∈ rows b := members ▸ List.mem_toFinset.mpr hj
      have nr : j ≠ i := fun eq => outside _ mb (eq ▸ stored)
      have na : j ≠ a := fun eq => (valid.issued _ mb j stored).2 (eq ▸ root)
      simp [attach,Function.update_of_ne nr,Function.update_of_ne na])
    by_cases eq : b=a
    · subst b
      have ne : i ≠ a := fun eq => privateRow (eq ▸ root)
      have first : attach idx i a i = nextAt xs .nil := by simp [attach,Function.update_of_ne ne,old.1]
      exact ⟨i::xs,⟨by simp [attach,nextAt],first,others⟩,
        List.nodup_cons.mpr ⟨fun m => outside _ mb (members ▸ List.mem_toFinset.mpr m),nd⟩,by simp [members]⟩
    · have ni : b ≠ i := fun e => privateRow (e ▸ mb)
      exact ⟨xs,⟨by simp [attach,Function.update_of_ne eq,Function.update_of_ne ni,old.1],others⟩,
        nd,by simpa [Function.update_of_ne eq] using members⟩

theorem enroll (s : WideMem) {idx : Index} {h : Storage} {owners : Finset ℕ} {rows : ℕ → Finset ℕ}
    (valid : Represents h idx owners rows) {a i : ℕ} (root : a ∈ owners) (live : i ∈ h.keys)
    (privateRow : i ∉ owners) (outside : ∀ b ∈ owners, i ∉ rows b)
    (hp : s.heap = place h idx) (ptr : s.reg 30 = .ptr a) (target : s.reg 36 = .ptr i) :
    ∃ t, (linkRow.code 5).Runs s t 5 s.size ∧ t.heap = place h (attach idx i a) ∧
      Represents h (attach idx i a) owners (Function.update rows a (insert i (rows a))) ∧
      ∀ k : Reg, k ≠ 31 → t.reg k = s.reg k := by
  let u := s.put 31 (idx a)
  have rd : (load 30 9 31 : WideCode).exec s = some u := readIndex hp ptr (valid.roots a root)
  let v : WideMem := {u with heap := place h (Function.update idx i (idx a))}
  have wr : (Script.atom (.write 36 9 31) : WideCode).exec u = some v := writeIndex (s := u) (src := 31) hp target live
  have wr' := writeIndex (s := v) (src := 36) rfl (show v.reg 30 = .ptr a from ptr) (valid.roots a root)
  let t : WideMem := {v with heap := place h (attach idx i a)}
  have last : (Script.atom (.write 30 9 36) : WideCode).exec v = some t := by
    simpa only [t,attach,show v.reg 36 = .ptr i from target] using wr'
  have exec : linkRow.exec s = some t := by
    unfold linkRow
    rw [Script.exec,rd,Option.bind_some,Script.exec,wr,Option.bind_some,last]
  exact ⟨t,(Script.sound _ 5 exec).1,rfl,represents_attach valid root live privateRow outside,
    fun k ne => Function.update_of_ne ne ..⟩

end DCH.Merger.Physical.BridgeCode.EventIndex
