module

public import DCH.FingerTree.LeafBuild
import Mathlib.Tactic

/-! Build one parent of the next level. The input child cursor moves past the
last child, the previous output parent receives a forward link, and every
child's backlink is updated to the freshly allocated record. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code.BulkGroup
open PointerMachine

inductive Batch
  | pair (a b : ℕ)
  | triple (a b c : ℕ)

def Batch.cs : Batch → Children ℕ | .pair a b => .two a b | .triple a b c => .three a b c
def Batch.first : Batch → ℕ | .pair a _ | .triple a _ _ => a
def Batch.last : Batch → ℕ | .pair _ b | .triple _ _ b => b
def Batch.lastReg : Batch → Fin 10 | .pair .. => 2 | .triple .. => 3

def Batch.family (b : Batch) : List Op := (familyCode (familyArity b.cs)).map Op.put

/-- Register 4 holds nil. Register 8 is the previous parent, register 7 the
first unconsumed child, and register 9 the head of the output level. -/
def Batch.install (b : Batch) : List Op :=
  [.allocate 0] ++ b.family ++ [.read 1 7 5,.read b.lastReg 8 6,.put ⟨0,7,5⟩,
    .put ⟨0,8,6⟩,.put ⟨0,0,8⟩,.read b.lastReg 1 7]

def connect (first : Bool) : List Op :=
  (if first then [.copy 0 9] else [.put ⟨8,1,0⟩]) ++ [.copy 0 8]

def root (prev : Word) (cs : Children ℕ) (low high : Word) (i : Fin 9) : Word :=
  match i.val with
  | 0 => prev | 7 => low | 8 => high
  | j+3 => (((cs.list[j]?).map Word.ptr).getD .nil)
  | _ => .nil

structure Ready (m : Memory) (b : Batch) where
  record : ℕ → Fin 9 → Word
  live : ∀ a ∈ b.cs.list, m.heap.lookup a = some (record a)
  regs : ∀ j : Fin 4, m.regs ⟨j.val+1,by omega⟩ = ((b.cs.list[j.val]?).map Word.ptr).getD .nil

theorem updateFamily (m : Memory) (b : Batch) (ok : Ready m b) (unique : b.cs.list.Nodup) :
    ∃ n, runOps m b.install = some n ∧ n.regs 0 = .ptr m.fresh ∧ n.regs 8 = m.regs 8 ∧
      n.regs 9 = m.regs 9 ∧ n.regs 4 = m.regs 4 ∧ n.regs 7 = ok.record b.last 1 ∧
      n.heap.keys = insert m.fresh m.heap.keys ∧
      n.heap.lookup m.fresh = some (root (m.regs 8) b.cs (ok.record b.first 7) (ok.record b.last 8)) ∧
      (∀ a ∈ b.cs.list, n.heap.lookup a = some (Function.update (ok.record a) 2 (.ptr m.fresh))) ∧
      ∀ u ∉ m.fresh :: b.cs.list, n.heap.lookup u = m.heap.lookup u := by
  obtain ⟨rec,live,regs⟩ := ok
  have r1 := regs 0
  have r2 := regs 1
  have r3 := regs 2
  have r4 := regs 3
  have fresh (x : ℕ) (h : x ∈ b.cs.list) : m.fresh ≠ x :=
    fun eq => m.fresh_absent (eq ▸ Finmap.mem_of_lookup_eq_some (live x h))
  cases b with
  | pair a b =>
    have ha := live a (by simp [Batch.cs,Children.list])
    have hb := live b (by simp [Batch.cs,Children.list])
    have fa := fresh a (by simp [Batch.cs,Children.list])
    have fb := fresh b (by simp [Batch.cs,Children.list])
    have ab : a ≠ b := by simpa [Batch.cs,Children.list] using unique
    simp [Batch.cs,Children.list] at r1 r2 r3 r4
    let parent := (fun _ : Fin 9 => Word.nil)
    let c2 := Function.update (Function.update (Function.update (Function.update
      parent 3 (.ptr a)) 4 (.ptr b)) 5 .nil) 6 .nil
    let par := Function.update (Function.update (Function.update c2 7 (rec a 7)) 8 (rec b 8)) 0 (m.regs 8)
    let init := m.heap.insert m.fresh parent
    let children := ((init.insert m.fresh c2).insert a (Function.update (rec a) 2 (.ptr m.fresh))).insert b
      (Function.update (rec b) 2 (.ptr m.fresh))
    let heap := children.insert m.fresh par
    let reg := Function.update (Function.update (Function.update (Function.update m.regs 0 (.ptr m.fresh))
      5 (rec a 7)) 6 (rec b 8)) 7 (rec b 1)
    refine ⟨⟨reg,heap⟩,?_,by simp [reg],by simp [reg],by simp [reg],by simp [reg],by simp [reg,Batch.last],?_,?_,?_,?_⟩
    · simp [Batch.install,Batch.family,Batch.cs,Batch.lastReg,familyCode,familyArity,runOps,Op.apply,
        change,r1,r2,r3,r4,ha,hb,Ne.symm fa,Ne.symm fb,fa,fb,ab,Ne.symm ab,Finmap.lookup_insert_of_ne,
        reg,heap,children,par,c2,init,parent,Function.update]
    · have ma := Finmap.mem_of_lookup_eq_some ha
      have mb := Finmap.mem_of_lookup_eq_some hb
      ext u
      simp [heap,children,init,insertKeys,Finmap.mem_keys]
      grind
    · rw [show heap.lookup m.fresh = some par from Finmap.lookup_insert _]
      congr 1
      funext j
      fin_cases j <;> simp [par,c2,parent,root,Batch.cs,Batch.first,Batch.last,Children.list,Function.update]
    · intro x hx
      simp [Batch.cs,Children.list] at hx
      rcases hx with rfl|rfl <;> simp [heap,children,Finmap.lookup_insert_of_ne,Ne.symm fa,Ne.symm fb,ab]
    · intro u hu
      simp [Batch.cs,Children.list] at hu
      simp [heap,children,init,Finmap.lookup_insert_of_ne,hu]
  | triple a b c =>
    have ha := live a (by simp [Batch.cs,Children.list])
    have hb := live b (by simp [Batch.cs,Children.list])
    have hc := live c (by simp [Batch.cs,Children.list])
    have fa := fresh a (by simp [Batch.cs,Children.list])
    have fb := fresh b (by simp [Batch.cs,Children.list])
    have fc := fresh c (by simp [Batch.cs,Children.list])
    have hh : (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by simpa [Batch.cs,Children.list] using unique
    obtain ⟨⟨ab,ac⟩,bc⟩ := hh
    simp [Batch.cs,Children.list] at r1 r2 r3 r4
    let parent := (fun _ : Fin 9 => Word.nil)
    let c3 := Function.update (Function.update (Function.update (Function.update
      parent 3 (.ptr a)) 4 (.ptr b)) 5 (.ptr c)) 6 .nil
    let par := Function.update (Function.update (Function.update c3 7 (rec a 7)) 8 (rec c 8)) 0 (m.regs 8)
    let init := m.heap.insert m.fresh parent
    let children := (((init.insert m.fresh c3).insert a (Function.update (rec a) 2 (.ptr m.fresh))).insert b
      (Function.update (rec b) 2 (.ptr m.fresh))).insert c (Function.update (rec c) 2 (.ptr m.fresh))
    let heap := children.insert m.fresh par
    let reg := Function.update (Function.update (Function.update (Function.update m.regs 0 (.ptr m.fresh))
      5 (rec a 7)) 6 (rec c 8)) 7 (rec c 1)
    refine ⟨⟨reg,heap⟩,?_,by simp [reg],by simp [reg],by simp [reg],by simp [reg],by simp [reg,Batch.last],?_,?_,?_,?_⟩
    · simp [Batch.install,Batch.family,Batch.cs,Batch.lastReg,familyCode,familyArity,runOps,Op.apply,
        change,r1,r2,r3,r4,ha,hb,hc,Ne.symm fa,Ne.symm fb,Ne.symm fc,fa,fb,fc,
        ab,ac,Ne.symm ab,Ne.symm ac,Ne.symm bc,Finmap.lookup_insert_of_ne,
        reg,heap,children,par,c3,init,parent,Function.update]
    · have ma := Finmap.mem_of_lookup_eq_some ha
      have mb := Finmap.mem_of_lookup_eq_some hb
      have mc := Finmap.mem_of_lookup_eq_some hc
      ext u
      simp [heap,children,init,insertKeys,Finmap.mem_keys]
      grind
    · rw [show heap.lookup m.fresh = some par from Finmap.lookup_insert _]
      congr 1
      funext j
      fin_cases j <;> simp [par,c3,parent,root,Batch.cs,Batch.first,Batch.last,Children.list,Function.update]
    · intro x hx
      simp [Batch.cs,Children.list] at hx
      rcases hx with rfl|rfl|rfl <;> simp [heap,children,Finmap.lookup_insert_of_ne,Ne.symm fa,Ne.symm fb,Ne.symm fc,ab,ac,bc]
    · intro u hu
      simp [Batch.cs,Children.list] at hu
      simp [heap,children,init,Finmap.lookup_insert_of_ne,hu]

def attachParent (prev : Option ℕ) (a : ℕ) (m : Storage) : Storage :=
  match prev with
  | none => m
  | some q => match m.lookup q with
    | none => m
    | some v => m.insert q (Function.update v 1 (.ptr a))

theorem attach_keys (prev : Option ℕ) (a : ℕ) (m : Storage) :
    (attachParent prev a m).keys = m.keys := by
  cases prev with
  | none => rfl
  | some q =>
    cases h : m.lookup q with
    | none => simp [attachParent,h]
    | some v =>
      rw [attachParent,h,insertKeys]
      exact Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some h)

theorem connect_end (last : Option ℕ) (a : ℕ) (m : Memory) (parent : m.regs 0 = .ptr a)
    (prev : m.regs 8 = (last.map Word.ptr).getD .nil)
    (live : ∀ q ∈ last, (m.heap.lookup q).isSome) :
    ∃ n, runOps m (connect last.isNone) = some n ∧ n.regs 8 = .ptr a ∧ n.regs 7 = m.regs 7 ∧
      n.regs 4 = m.regs 4 ∧ n.regs 9 = (if last.isNone then .ptr a else m.regs 9) ∧
      n.heap = attachParent last a m.heap := by
  cases last with
  | none => simp [connect,attachParent,runOps,Op.apply,parent,Function.update]
  | some q =>
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (live q (by simp))
    simp [connect,attachParent,runOps,Op.apply,change,parent,prev,hv,Function.update]

/-- The entire group installation, including its front/back links into the
new level and the updated cursor for the following group. -/
theorem buildStateFields (m : Memory) (b : Batch) (ok : Ready m b) (unique : b.cs.list.Nodup)
    (prev : Option ℕ) (prev_ok : m.regs 8 = (prev.map Word.ptr).getD .nil)
    (prev_live : ∀ q ∈ prev, (m.heap.lookup q).isSome) (separate : ∀ q ∈ prev, q ∉ b.cs.list) :
    let ops := b.install ++ connect prev.isNone
    ∃ n : Memory, runOps m ops = some n ∧ n.regs 4 = m.regs 4 ∧
      n.regs 9 = (if prev.isNone then .ptr m.fresh else m.regs 9) ∧
      n.regs 8 = .ptr m.fresh ∧ n.regs 7 = ok.record b.last 1 ∧
      n.heap.keys = insert m.fresh m.heap.keys ∧
      n.heap.lookup m.fresh = some (root (m.regs 8) b.cs (ok.record b.first 7) (ok.record b.last 8)) ∧
      (∀ a ∈ b.cs.list, n.heap.lookup a = some (Function.update (ok.record a) 2 (.ptr m.fresh))) ∧
      (∀ q ∈ prev, read n.heap q 1 = some (.ptr m.fresh)) ∧
      (∀ q ∈ prev, ∀ f ≠ (1 : Fin 9), read n.heap q f = read m.heap q f) ∧
      ∀ u ∉ m.fresh :: b.cs.list, some u ≠ prev → n.heap.lookup u = m.heap.lookup u := by
  let ops := b.install ++ connect prev.isNone
  obtain ⟨t,rt,p0,p8,p9,p4,p7,keys,par,children,frame⟩ := updateFamily m b ok unique
  have fresh (q : ℕ) (h : q ∈ prev) : m.fresh ≠ q := by
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (prev_live q h)
    exact fun eq => m.fresh_absent (eq ▸ Finmap.mem_of_lookup_eq_some hv)
  have current (q : ℕ) (h : q ∈ prev) : t.heap.lookup q = m.heap.lookup q :=
    frame q (by simp [Ne.symm (fresh q h),separate q h])
  have live (q : ℕ) (h : q ∈ prev) : (t.heap.lookup q).isSome := by rw [current q h]; exact prev_live q h
  obtain ⟨z,rz,z8,z7,z4,z9,zm⟩ := connect_end prev m.fresh t p0 (p8.trans prev_ok) live
  have full : runOps m ops = some z := by change runOps m (b.install ++ connect prev.isNone) = _; rw [run_append,rt]; exact rz
  refine ⟨z,full,z4.trans p4,by simpa [p9] using z9,z8,z7.trans p7,?_,?_,?_,?_,?_,?_⟩
  · rw [zm,attach_keys,keys]
  · rw [zm]
    cases prev with
    | none => exact par
    | some q =>
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (live q (by simp))
      simp [attachParent,hv,Finmap.lookup_insert_of_ne,fresh q (by simp),par]
  · intro a ha
    rw [zm]
    cases prev with
    | none => exact children a ha
    | some q =>
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (live q (by simp))
      have ne : a ≠ q := fun e => separate q (by simp) (e ▸ ha)
      simp [attachParent,hv,Finmap.lookup_insert_of_ne,ne,children a ha]
  · intro q h
    cases prev with
    | none => simp at h
    | some p =>
      have eq : q = p := Eq.symm (by simpa using h)
      subst p
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (live q (by simp))
      simp [zm,attachParent,hv,read]
  · intro q h f hf
    cases prev with
    | none => simp at h
    | some p =>
      have eq : q = p := Eq.symm (by simpa using h)
      subst p
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (live q (by simp))
      have actual := (current q (by simp)).symm.trans hv
      simp [zm,attachParent,hv,read,actual,Function.update,hf]
  · intro u h hp
    rw [zm]
    cases prev with
    | none => exact frame u h
    | some q =>
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (live q (by simp))
      have ne : u ≠ q := by simpa using hp
      simp [attachParent,hv,Finmap.lookup_insert_of_ne,ne,frame u h]

theorem buildState (m : Memory) (b : Batch) (ok : Ready m b) (unique : b.cs.list.Nodup)
    (prev : Option ℕ) (prev_ok : m.regs 8 = (prev.map Word.ptr).getD .nil)
    (prev_live : ∀ q ∈ prev, (m.heap.lookup q).isSome) (separate : ∀ q ∈ prev, q ∉ b.cs.list) :
    let ops := b.install ++ connect prev.isNone
    ∃ n : Memory, runOps m ops = some n ∧ n.regs 4 = m.regs 4 ∧
      n.regs 9 = (if prev.isNone then .ptr m.fresh else m.regs 9) ∧
      n.regs 8 = .ptr m.fresh ∧ n.regs 7 = ok.record b.last 1 ∧
      n.heap.keys = insert m.fresh m.heap.keys ∧
      n.heap.lookup m.fresh = some (root (m.regs 8) b.cs (ok.record b.first 7) (ok.record b.last 8)) ∧
      (∀ a ∈ b.cs.list, n.heap.lookup a = some (Function.update (ok.record a) 2 (.ptr m.fresh))) ∧
      (∀ q ∈ prev, read n.heap q 1 = some (.ptr m.fresh)) ∧
      ∀ u ∉ m.fresh :: b.cs.list, some u ≠ prev → n.heap.lookup u = m.heap.lookup u := by
  let ops := b.install ++ connect prev.isNone
  obtain ⟨n,run,r4,r9,r8,r7,ks,par,ch,old,_,outside⟩ :=
    buildStateFields m b ok unique prev prev_ok prev_live separate
  exact ⟨n,run,r4,r9,r8,r7,ks,par,ch,old,outside⟩


/-- The entire group installation, including its front/back links into the
new level and the updated cursor for the following group. -/
theorem buildParent (m : Memory) (b : Batch) (ok : Ready m b) (unique : b.cs.list.Nodup)
    (prev : Option ℕ) (prev_ok : m.regs 8 = (prev.map Word.ptr).getD .nil)
    (prev_live : ∀ q ∈ prev, (m.heap.lookup q).isSome) (separate : ∀ q ∈ prev, q ∉ b.cs.list) :
    let ops := b.install ++ connect prev.isNone
    ∃ n : Memory, ∃ call : (program ops).Call (m.atPC ops 0) (n.atPC ops ⟨ops.length,by omega⟩),
      call.time = b.cs.list.length+13 ∧ call.space ≤ m.heap.keys.card+1 ∧
      n.regs 8 = .ptr m.fresh ∧ n.regs 7 = ok.record b.last 1 ∧
      n.heap.keys = insert m.fresh m.heap.keys ∧
      n.heap.lookup m.fresh = some (root (m.regs 8) b.cs (ok.record b.first 7) (ok.record b.last 8)) ∧
      (∀ a ∈ b.cs.list, n.heap.lookup a = some (Function.update (ok.record a) 2 (.ptr m.fresh))) ∧
      (∀ q ∈ prev, read n.heap q 1 = some (.ptr m.fresh)) ∧
      ∀ u ∉ m.fresh :: b.cs.list, some u ≠ prev → n.heap.lookup u = m.heap.lookup u := by
  let ops := b.install ++ connect prev.isNone
  obtain ⟨n,run,_,_,spec⟩ := buildState m b ok unique prev prev_ok prev_live separate
  obtain ⟨call,ht,hs⟩ := run_program ops m n run
  refine ⟨n,call,ht.trans ?_,hs.trans ?_,spec⟩
  · cases b <;> cases prev <;> rfl
  · cases b <;> cases prev <;> simp [ops,Batch.install,Batch.family,Batch.cs,familyCode,familyArity,connect,Op.allocations]

end DCH.FingerTree.Code.BulkGroup
