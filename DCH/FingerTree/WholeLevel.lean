module

public import DCH.FingerTree.LevelPass
import Mathlib.Tactic

/-! A complete bulk-loading level. The initial level is read by next pointers.
The terminal cases pair the last two children or group the last three. The
cost is linear in the number of emitted parents, with one record per parent. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code.BulkGroup.Pass
open PointerMachine Flow

def head : List ℕ → Word | [] => .nil | a::_ => .ptr a

def source (m : Storage) : List ℕ → Prop
  | [] => True
  | a::xs => (∃ v, m.lookup a = some v ∧ v 1 = head xs) ∧ source m xs

def cell (m : Storage) (a : ℕ) : Fin 9 → Word := (m.lookup a).getD (fun _ => .nil)

theorem source.exists (m : Storage) (xs : List ℕ) (known : source m xs) (a : ℕ) (h : a ∈ xs) :
    ∃ v, m.lookup a = some v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · obtain ⟨⟨v,hv,_⟩,_⟩ := known; exact ⟨v,hv⟩
    · exact ih known.2 ht

theorem source.read (m : Storage) (xs : List ℕ) (s : source m xs) (a : ℕ) (h : a ∈ xs) :
    m.lookup a = some (cell m a) := by
  obtain ⟨v,hv⟩ := s.exists m xs a h
  simp [cell,hv]

theorem source_change (m n : Storage) (xs : List ℕ) (s : source m xs)
    (eq : ∀ u ∈ xs, n.lookup u = m.lookup u) : source n xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨v,hv,hn⟩,tail⟩ := s
    exact ⟨⟨v,(eq x (by simp)).trans hv,hn⟩,ih tail (fun u hu => eq u (by simp [hu]))⟩

/-- Only the first group is materialized by this proof view. The machine
reads the corresponding three or four next fields. -/
structure Front (xs : List ℕ) where
  batch : Batch
  rest : List ℕ
  items : xs = batch.cs.list++rest
  complete : rest = [] ∨ 2 ≤ rest.length
  size : 2 ≤ batch.cs.list.length ∧ batch.cs.list.length ≤ 3
  input : ∀ (m : Memory), source m.heap xs → m.regs 7 = head xs →
    ReadyInput m batch (head rest)

def chooseFront (xs : List ℕ) (h : 2 ≤ xs.length) : Front xs :=
  match xs with
  | [] | [_] => False.elim (by simp at h)
  | [a,b] => ⟨.pair a b,[],rfl,Or.inl rfl,by simp [Batch.cs,Children.list],by
    intro m s p
    refine ⟨cell m.heap,fun u hu => s.read m.heap _ u hu,p,?_⟩
    obtain ⟨⟨va,ha,na⟩,⟨vb,hb,nb⟩,_⟩ := s
    simp [cell,ha,hb,na,nb,head]⟩
  | [a,b,c] => ⟨.triple a b c,[],rfl,Or.inl rfl,by simp [Batch.cs,Children.list],by
    intro m s p
    refine ⟨cell m.heap,fun u hu => s.read m.heap _ u hu,p,?_⟩
    obtain ⟨⟨va,ha,na⟩,⟨vb,hb,nb⟩,⟨vc,hc,nc⟩,_⟩ := s
    simp [cell,ha,hb,hc,na,nb,nc,head]⟩
  | a::b::c::d::tail => ⟨.pair a b,c::d::tail,rfl,Or.inr (by simp),by simp [Batch.cs,Children.list],by
    intro m s p
    refine ⟨cell m.heap,?_,p,?_⟩
    · intro u hu
      apply s.read m.heap _ u
      simp [Batch.cs,Children.list] at hu
      rcases hu with rfl|rfl <;> simp
    · obtain ⟨⟨va,ha,na⟩,⟨vb,hb,nb⟩,⟨vc,hc,nc⟩,_⟩ := s
      simp [cell,ha,hb,na,nb,head]
      exact ⟨_,_,hc,nc⟩⟩

theorem source_append (m : Storage) (l r : List ℕ) (s : source m (l++r)) : source m r := by
  induction l with
  | nil => exact s
  | cons a l ih => exact ih s.2

/-- Each parent adopts a pair or triple of consecutive children, retaining
the low/high keys of the outer children. The list order records their leaf
order before and after the pass. -/
structure Family (before after_ : Storage) (prev : Word) (p : ℕ) (b : Batch) : Prop where
  parent : ∀ f : Fin 9, f ≠ 1 → read after_ p f =
    some (root prev b.cs (cell before b.first 7) (cell before b.last 8) f)
  children : ∀ a ∈ b.cs.list, after_.lookup a =
    some (Function.update (cell before a) 2 (.ptr p))

inductive Groups (before after_ : Storage) : Word → List ℕ → List ℕ → Prop
  | nil (prev : Word) : Groups before after_ prev [] []
  | cons {prev p b xs ps} (one : Family before after_ prev p b)
      (more : Groups before after_ (.ptr p) xs ps) : Groups before after_ prev (b.cs.list++xs) (p::ps)

theorem Groups.before {m z n : Storage} {prev xs ps} (g : Groups z n prev xs ps)
    (same : ∀ a ∈ xs, z.lookup a = m.lookup a) : Groups m n prev xs ps := by
  induction g with
  | nil => exact .nil _
  | @cons prev p b xs ps item _ ih =>
    have take (a : ℕ) (h : a ∈ b.cs.list) : cell z a = cell m a := by
      simp [cell,same a (List.mem_append_left _ h)]
    have left : b.first ∈ b.cs.list := by cases b <;> simp [Batch.cs,Batch.first,Children.list]
    have right : b.last ∈ b.cs.list := by cases b <;> simp [Batch.cs,Batch.last,Children.list]
    refine .cons ⟨?_,?_⟩ (ih (fun a h => same a (List.mem_append_right _ h)))
    · intro f hf
      rw [item.parent f hf,take _ left,take _ right]
    · intro a h
      rw [item.children a h,take a h]

theorem walkLevelFields (m : Memory) (xs : List ℕ) (uniq : xs.Nodup) (ready : source m.heap xs)
    (ok : xs = [] ∨ 2 ≤ xs.length) (ptr : m.regs 7 = head xs) (null : m.regs 4 = .nil)
    (prev : Option ℕ) (p8 : m.regs 8 = (prev.map Word.ptr).getD .nil)
    (prior : ∀ q ∈ prev, (m.heap.lookup q).isSome) (disjoint : ∀ q ∈ prev, q ∉ xs) :
    ∃ n : Memory, ∃ parents : List ℕ,
      Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 0) m) (Flow.state blocks (entry blocks 9) n)
        (27*parents.length+1) (m.heap.keys.card+parents.length) ∧
      n.heap.keys.card = m.heap.keys.card+parents.length ∧ parents.Nodup ∧
      (∀ u ∈ parents, u ∉ m.heap.keys) ∧ source n.heap parents ∧
      (∀ q ∈ prev, read n.heap q 1 = (if parents.isEmpty then read m.heap q 1 else some (head parents))) ∧
      (∀ u, u ∈ m.heap.keys → u ∉ xs → some u ≠ prev → n.heap.lookup u = m.heap.lookup u) ∧
      2*parents.length ≤ xs.length ∧ xs.length ≤ 3*parents.length ∧
      n.regs 4 = .nil ∧ n.regs 9 = (if prev.isNone && !parents.isEmpty then head parents else m.regs 9) ∧
      Groups m.heap n.heap ((prev.map Word.ptr).getD .nil) xs parents ∧
      (∀ q ∈ prev, ∀ f ≠ (1 : Fin 9), read n.heap q f = read m.heap q f) := by
  by_cases empty : xs = []
  · subst xs
    have w := block blocks (b := 0) (dst := 9) (m := m) (n := m) rfl
      (by simp [blocks,Flow.Jump.target,ptr,head,null])
    refine ⟨m,[],by simpa [blocks] using w,by simp,by simp,by simp,True.intro,?_,by simp,by simp,by simp,null,by simp,.nil _,by simp⟩
    simp
  · have pos := ok.resolve_left empty
    let f := chooseFront xs pos
    let ic := f.input m ready ptr
    have eq := f.items
    have sub : source m.heap f.rest := source_append _ f.batch.cs.list _ (eq ▸ ready)
    have nodup := List.nodup_append.mp (show (f.batch.cs.list++f.rest).Nodup from eq ▸ uniq)
    have dj (q : ℕ) (hq : q ∈ prev) : q ∉ f.batch.cs.list := fun h => disjoint q hq (eq ▸ List.mem_append_left _ h)
    obtain ⟨z,wr,z8,z7,z4,z9,keys,par,child,newlink,prevOther,frame⟩ := roundFields m f.batch ic nodup.1 prev p8 null prior dj
    have nz : (z.heap.lookup m.fresh).isSome := by simp [par]
    have freshRest : m.fresh ∉ f.rest := by
      intro h
      obtain ⟨v,hv⟩ := sub.exists m.heap _ _ h
      exact m.fresh_absent (Finmap.mem_of_lookup_eq_some hv)
    have restFrame (u : ℕ) (hu : u ∈ f.rest) : z.heap.lookup u = m.heap.lookup u := by
      apply frame
      · have hn : u ≠ m.fresh := fun e => freshRest (e ▸ hu)
        have no : u ∉ f.batch.cs.list := fun h => nodup.2.2 u h u hu rfl
        simp [hn,no]
      · intro e
        exact disjoint u (e ▸ (by simp)) (eq ▸ List.mem_append_right _ hu)
    have before : (∀ q ∈ some m.fresh, (z.heap.lookup q).isSome) := by simpa using nz
    have apart : ∀ q ∈ some m.fresh, q ∉ f.rest := by simpa using freshRest
    obtain ⟨n,ps,w,card,un,fresh,links,after_,ext,lower,upper,endnull,endhead,groups,other⟩ :=
      walkLevelFields z f.rest nodup.2.1 (source_change _ _ _ sub restFrame) f.complete z7 z4 (some m.fresh) z8 before apart
    have count : z.heap.keys.card = m.heap.keys.card+1 := by rw [keys,Finset.card_insert_of_notMem m.fresh_absent]
    have liveParent : m.fresh ∈ z.heap.keys := by simp [keys]
    have liveOld (u : ℕ) (h : u ∈ m.heap.keys) : u ∈ z.heap.keys := by simp [keys,h]
    have parentNext : ∃ v, n.heap.lookup m.fresh = some v ∧ v 1 = head ps := by
      cases ps with
      | nil =>
        have hp := after_ m.fresh (by simp)
        change read n.heap m.fresh 1 = read z.heap m.fresh 1 at hp
        have init : read z.heap m.fresh 1 = some .nil := by simp [read,par,root]
        exact fetch (hp.trans init)
      | cons p ps => exact fetch (after_ m.fresh (by simp))
    have oldFrame (u : ℕ) (hu : u ∈ m.heap.keys) (hxs : u ∉ xs) (hp : some u ≠ prev) :
        n.heap.lookup u = m.heap.lookup u := by
      have hr : u ∉ f.rest := fun h => hxs (eq ▸ List.mem_append_right _ h)
      have hf : u ≠ m.fresh := fun e => m.fresh_absent (e ▸ hu)
      have hc : u ∉ f.batch.cs.list := fun h => hxs (eq ▸ List.mem_append_left _ h)
      exact (ext u (liveOld u hu) hr (by simpa using hf)).trans (frame u (by simp [hf,hc]) hp)
    refine ⟨n,m.fresh::ps,?_,?_,?_,?_,⟨parentNext,links⟩,?_,oldFrame,?_,?_,endnull,?_,?_,?_⟩
    · have full := wr.then_ w
      exact full.weaken (by simp; omega) (by rw [count]; simp; omega)
    · simp [card,count]; omega
    · exact List.nodup_cons.mpr ⟨fun h => fresh _ h liveParent,un⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact m.fresh_absent
      · exact fun h => fresh u hu (liveOld u h)
    · intro q hq
      have old := newlink q hq
      have fin := ext q (liveOld q (Finmap.mem_of_lookup_eq_some (Option.isSome_iff_exists.mp (prior q hq)).choose_spec))
        (fun h => disjoint q hq (eq ▸ List.mem_append_right _ h)) (by
          intro e
          have he := Option.some.inj e
          exact m.fresh_absent (he ▸ Finmap.mem_of_lookup_eq_some (Option.isSome_iff_exists.mp (prior q hq)).choose_spec))
      change read n.heap q 1 = some (.ptr m.fresh)
      simpa [read,fin] using old
    · have hs := f.size.1
      have hl := congrArg List.length eq
      simp at hl ⊢
      omega
    · have hs := f.size.2
      have hl := congrArg List.length eq
      simp at hl ⊢
      omega
    · simpa [z9,head] using endhead
    · rw [eq]
      apply Groups.cons _ (groups.before restFrame)
      have same (a : ℕ) (h : a ∈ f.batch.cs.list) : ic.records a = cell m.heap a := by
        simp [cell,ic.live a h]
      have left : f.batch.first ∈ f.batch.cs.list := by cases f.batch <;> simp [Batch.cs,Batch.first,Children.list]
      have right : f.batch.last ∈ f.batch.cs.list := by cases f.batch <;> simp [Batch.cs,Batch.last,Children.list]
      constructor
      · intro field hf
        rw [other m.fresh (by simp) field hf]
        simp [read,par,same _ left,same _ right,p8]
      · intro a h
        have hv := Finmap.mem_of_lookup_eq_some (ic.live a h)
        have ne : a ≠ m.fresh := fun e => m.fresh_absent (e ▸ hv)
        rw [ext a (liveOld a hv) (fun hh => nodup.2.2 a h a hh rfl) (by simpa using ne),child a h,same a h]
    · intro q hq field hf
      have hv := Finmap.mem_of_lookup_eq_some (Option.isSome_iff_exists.mp (prior q hq)).choose_spec
      have ne : q ≠ m.fresh := fun e => m.fresh_absent (e ▸ hv)
      have fin := ext q (liveOld q hv) (fun h => disjoint q hq (eq ▸ List.mem_append_right _ h)) (by simpa using ne)
      exact (congrArg (fun v => v.map (fun r : Fin 9 → Word => r field)) fin).trans (prevOther q hq field hf)
termination_by xs.length
decreasing_by
  change f.rest.length < xs.length
  have hs := f.size.1
  have hl := congrArg List.length f.items
  simp at hl
  omega

theorem walkLevel (m : Memory) (xs : List ℕ) (uniq : xs.Nodup) (ready : source m.heap xs)
    (ok : xs = [] ∨ 2 ≤ xs.length) (ptr : m.regs 7 = head xs) (null : m.regs 4 = .nil)
    (prev : Option ℕ) (p8 : m.regs 8 = (prev.map Word.ptr).getD .nil)
    (prior : ∀ q ∈ prev, (m.heap.lookup q).isSome) (disjoint : ∀ q ∈ prev, q ∉ xs) :
    ∃ n : Memory, ∃ parents : List ℕ,
      Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 0) m) (Flow.state blocks (entry blocks 9) n)
        (27*parents.length+1) (m.heap.keys.card+parents.length) ∧
      n.heap.keys.card = m.heap.keys.card+parents.length ∧ parents.Nodup ∧
      (∀ u ∈ parents, u ∉ m.heap.keys) ∧ source n.heap parents ∧
      (∀ q ∈ prev, read n.heap q 1 = (if parents.isEmpty then read m.heap q 1 else some (head parents))) ∧
      (∀ u, u ∈ m.heap.keys → u ∉ xs → some u ≠ prev → n.heap.lookup u = m.heap.lookup u) ∧
      2*parents.length ≤ xs.length ∧ xs.length ≤ 3*parents.length ∧
      n.regs 4 = .nil ∧ n.regs 9 = (if prev.isNone && !parents.isEmpty then head parents else m.regs 9) := by
  obtain ⟨n,ps,w,c,u,f,s,p,fr,lo,hi,r4,r9,_,_⟩ := walkLevelFields m xs uniq ready ok ptr null prev p8 prior disjoint
  exact ⟨n,ps,w,c,u,f,s,p,fr,lo,hi,r4,r9⟩

/-- With empty output handles, the machine returns the new level's head.
The terminal machine state includes the complete newly allocated level. -/
theorem levelCall (m : Memory) (xs : List ℕ) (uniq : xs.Nodup) (ready : source m.heap xs)
    (ok : 2 ≤ xs.length) (ptr : m.regs 7 = head xs) (null : m.regs 4 = .nil) (prev : m.regs 8 = .nil) :
    ∃ n : Memory, ∃ parents : List ℕ, ∃ call : (Flow.machine blocks).Call (Flow.state blocks (entry blocks 0) m)
      (Flow.state blocks (entry blocks 9) n), call.time ≤ 27*parents.length+1 ∧
      call.space ≤ m.heap.keys.card+parents.length ∧ n.heap.keys.card = m.heap.keys.card+parents.length ∧
      parents.Nodup ∧ source n.heap parents ∧ n.regs 9 = head parents ∧ n.regs 4 = .nil ∧
      2*parents.length ≤ xs.length ∧ xs.length ≤ 3*parents.length := by
  obtain ⟨n,ps,w,size,uniq',_,links,_,_,lo,hi,n0,n9⟩ := walkLevel m xs uniq ready (Or.inr ok) ptr
    null none prev (by simp) (by simp)
  obtain ⟨c,ct,cs⟩ := w.call (halt blocks (b := 9) rfl rfl n)
  have nonempty : ps ≠ [] := fun h => by
    have hz : xs = [] := by simpa [h] using hi
    simp [hz] at ok
  refine ⟨n,ps,c,ct,cs,size,uniq',links,?_,n0,lo,hi⟩
  cases ps <;> simp_all

end DCH.FingerTree.Code.BulkGroup.Pass
