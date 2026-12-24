module

public import DCH.Merger.SourceTags
public import DCH.Merger.Machine.Incidence
import Mathlib.Tactic

/-! Store the mixed incoming edges of the visible union in one
pointer-machine pass. A shared vertex uses its left source. Registers
one and two retain the previous address when it is absent from the
corresponding source, and hold null otherwise. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.BridgeTable
open PointerMachine FingerTree.Code FingerTree.Code.Flow
open scoped Classical

def blocks (b : Fin 7) : Block (Fin 7) :=
  match b.val with
  | 0 => ⟨[],.equal 0 3 6 1⟩
  | 1 => ⟨[.read 0 3 4],.equal 4 3 2 3⟩
  | 2 => ⟨[.put ⟨0,2,2⟩,.copy 0 1,.read 0 4 4],.equal 4 3 4 5⟩
  | 3 => ⟨[.put ⟨0,2,1⟩,.copy 3 1,.read 0 4 4],.equal 4 3 4 5⟩
  | 4 => ⟨[.copy 0 2,.read 0 5 0],.go 0⟩
  | 5 => ⟨[.copy 3 2,.read 0 5 0],.go 0⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 7) (m : Memory) := state blocks (entry blocks b) m
abbrev Run (b c : Fin 7) (m n : Memory) (k : ℕ) := Trace (machine blocks) (At b m) (At c n) k m.heap.keys.card

def flag (addr : ℕ) (b : Bool) : Word := if b then .ptr addr else .nil
def missing (loc : Point → ℕ) (b : Bool) (q : Point) : Word := if b then .nil else .ptr (loc q)
def missed (loc : Point → ℕ) (p : Option SourceTag) (left : Bool) : Word :=
  (p.map (fun q => missing loc (if left then q.left else q.right) q.point)).getD .nil

def head (loc : Point → ℕ) (xs : List SourceTag) := Publish.encode loc (xs.head?.map SourceTag.point)

def Stream (h : Storage) (loc : Point → ℕ) : List SourceTag → Prop
  | [] => True
  | q::qs => ∃ row, h.lookup (loc q.point) = some row ∧ row 5 = head loc qs ∧
      row 3 = flag (loc q.point) q.left ∧ row 4 = flag (loc q.point) q.right ∧ Stream h loc qs

def Frame (h h' : Storage) (loc : Point → ℕ) (xs : List SourceTag) :=
  ∀ u f, (u ∉ xs.map (loc ∘ SourceTag.point) ∨ f ≠ 2) →
    FingerTree.Code.read h' u f = FingerTree.Code.read h u f

theorem Stream.update {h : Storage} {loc : Point → ℕ} {xs : List SourceTag} (s : Stream h loc xs)
    {i : ℕ} {r : Fin 9 → Word} (lk : h.lookup i = some r) (v : Word) :
    Stream (h.insert i (Function.update r 2 v)) loc xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨row,look,next,left,right,rest⟩ := s
    by_cases e : loc q.point = i
    · rw [e,lk] at look
      obtain rfl := Option.some.inj look
      exact ⟨Function.update r 2 v,by rw [e,Finmap.lookup_insert],by simpa [Function.update] using next,by simpa [Function.update] using left,
        by simpa [Function.update] using right,ih rest⟩
    · exact ⟨_,by simpa [Finmap.lookup_insert_of_ne,e] using look,next,left,right,ih rest⟩

private theorem compose {b c d : Fin 7} {m n z : Memory} {i j : ℕ}
    (left : Run b c m n i) (right : Run c d n z j) (same : n.heap.keys = m.heap.keys) :
    Run b d m z (i+j) := by simpa [same] using left.then_ right

private theorem step {q : SourceTag} {qs : List SourceTag} {m : Memory} {loc : Point → ℕ}
    {r : Fin 9 → Word} (lk : m.heap.lookup (loc q.point) = some r)
    (next : r 5 = head loc qs) (left : r 3 = flag (loc q.point) q.left) (right : r 4 = flag (loc q.point) q.right)
    (cursor : m.regs 0 = .ptr (loc q.point)) (null : m.regs 3 = .nil) :
    let v := if q.left then m.regs 1 else m.regs 2
    ∃ n, Run 0 0 m n 10 ∧ n.heap = m.heap.insert (loc q.point) (Function.update r 2 v) ∧
      n.regs 0 = head loc qs ∧ n.regs 1 = missing loc q.left q.point ∧
      n.regs 2 = missing loc q.right q.point ∧ n.regs 3 = .nil := by
  let v := if q.left then m.regs 1 else m.regs 2
  let r' := Function.update r 2 v
  let heap := m.heap.insert (loc q.point) r'
  let a : Memory := ⟨Function.update m.regs 4 (r 3),m.heap⟩
  let b : Memory := ⟨Function.update (Function.update a.regs 1 (missing loc q.left q.point)) 4 (r 4),heap⟩
  let n : Memory := ⟨Function.update (Function.update b.regs 2 (missing loc q.right q.point)) 0 (head loc qs),heap⟩
  have key : (loc q.point) ∈ m.heap.keys := Finmap.mem_of_lookup_eq_some lk
  have keys : heap.keys = m.heap.keys := by simp [heap,insertKeys,Finset.insert_eq_of_mem key]
  have initial := block blocks (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cursor,null])
  have go : Run 0 1 m m 1 := by simpa [blocks] using initial
  have s := block blocks (b:=1) (dst:=if q.left then 3 else 2) (m:=m) (n:=a)
    (by simp [blocks,runOps,Op.apply,cursor,lk,a])
    (by cases e : q.left <;> simp [blocks,Jump.target,a,left,e,flag,Function.update,null])
  have pick : Run 0 (if q.left then 3 else 2) m a 3 := compose go (by simpa [blocks,Op.allocations] using s) rfl
  have write : Run (if q.left then 3 else 2) (if q.right then 5 else 4) a b 4 := by
    have seg := block blocks (b:=if q.left then 3 else 2) (dst:=if q.right then 5 else 4) (m:=a) (n:=b)
      (by cases e : q.left <;> simp [blocks,runOps,Op.apply,change,a,b,heap,r',v,missing,e,cursor,lk,Function.update,null])
      (by cases e : q.left <;> cases er : q.right <;> simp [blocks,Jump.target,b,a,Function.update,right,er,flag,null])
    cases e : q.left <;> simpa [e,blocks,Op.allocations] using seg
  have advance : Run (if q.right then 5 else 4) 0 b n 3 := by
    have seg := block blocks (b:=if q.right then 5 else 4) (dst:=0) (m:=b) (n:=n)
      (by cases e : q.right <;> simp [blocks,runOps,Op.apply,b,n,heap,r',missing,e,a,Function.update,cursor,next,null])
      (by cases e : q.right <;> rfl)
    cases e : q.right <;> simpa [e,blocks,Op.allocations] using seg
  refine ⟨n,compose (compose pick write rfl) advance keys,rfl,by simp [n],by simp [n,b,Function.update],
    by simp [n,Function.update],by simp [n,b,a,Function.update,null]⟩

def links (loc : Point → ℕ) (prev : Option SourceTag) : List SourceTag → List (ℕ × Word)
  | [] => []
  | q::qs => (loc q.point,Publish.encode loc (incoming prev q))::links loc (some q) qs

private theorem value (loc : Point → ℕ) (prev : Option SourceTag) (q : SourceTag) :
    (if q.left then missed loc prev true else missed loc prev false) = Publish.encode loc (incoming prev q) := by
  cases prev with
  | none => simp [incoming,Publish.encode,missed]
  | some p =>
    cases l : q.left <;> cases a : p.left <;> cases b : p.right <;> simp [incoming,Publish.encode,missed,missing,l,a,b]

structure Outcome (loc : Point → ℕ) (prev : Option SourceTag) (xs : List SourceTag) (m n : Memory) : Prop where
  run : Run 0 6 m n (10*xs.length+1)
  keys : n.heap.keys = m.heap.keys
  table : ∀ a ∈ links loc prev xs, FingerTree.Code.read n.heap a.1 2 = some a.2
  frame : Frame m.heap n.heap loc xs

theorem walk (xs : List SourceTag) (loc : Point → ℕ) (prev : Option SourceTag) (m : Memory)
    (unique : (xs.map (loc ∘ SourceTag.point)).Nodup) (s : Stream m.heap loc xs)
    (cur : m.regs 0 = head loc xs) (l : m.regs 1 = missed loc prev true)
    (r : m.regs 2 = missed loc prev false) (null : m.regs 3 = .nil) :
    ∃ n, Outcome loc prev xs m n := by
  induction xs generalizing prev m with
  | nil =>
    have run := block blocks (b:=0) (dst:=6) (m:=m) (n:=m) rfl
      (by simp [blocks,Jump.target,cur,head,Publish.encode,null])
    exact ⟨m,⟨by simpa [blocks] using run,rfl,by simp [links],fun _ _ _ => rfl⟩⟩
  | cons q qs ih =>
    obtain ⟨row,lk,nxt,left,right,tail⟩ := s
    obtain ⟨n,run,heap,next,one,two,zero⟩ := step lk nxt left right (by simpa [head,Publish.encode] using cur) null
    let i := loc q.point
    let w := Publish.encode loc (incoming prev q)
    have stored : n.heap = m.heap.insert i (Function.update row 2 w) := by
      rw [heap,l,r,value]
    have key : i ∈ m.heap.keys := Finmap.mem_of_lookup_eq_some lk
    have keys : n.heap.keys = m.heap.keys := by rw [stored,insertKeys,Finset.insert_eq_of_mem key]
    obtain ⟨fresh,un⟩ := List.nodup_cons.mp unique
    have body : Stream n.heap loc qs := stored ▸ tail.update lk w
    obtain ⟨z,finish⟩ := ih (some q) n un body next (by simpa [missed] using one) (by simpa [missed] using two) zero
    refine ⟨z,⟨?_,finish.keys.trans keys,?_,?_⟩⟩
    · have trace := compose run finish.run keys
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using trace
    · intro a ha
      rcases List.mem_cons.mp ha with eq | there
      · subst a
        rw [finish.frame i 2 (.inl fresh),stored]
        simp [FingerTree.Code.read,w]
      · exact finish.table _ there
    · intro u f safe
      have keep : u ∉ qs.map (loc ∘ SourceTag.point) ∨ f ≠ 2 := safe.imp_left (fun old mem => old (.tail _ mem))
      rw [finish.frame u f keep,stored]
      by_cases e : u = i
      · subst u
        have no : f ≠ 2 := safe.resolve_left (by simp [i])
        simp [FingerTree.Code.read,Function.update,no,lk,i]
      · simp [FingerTree.Code.read,Finmap.lookup_insert_of_ne,e]

theorem links_cut (loc : Point → ℕ) (p : Option SourceTag) (l : List SourceTag) (q : SourceTag) (r : List SourceTag) :
    (loc q.point,Publish.encode loc (incoming (l.getLast?.or p) q)) ∈ links loc p (l++q::r) := by
  induction l generalizing p with
  | nil => simp [links]
  | cons x xs ih =>
    apply List.mem_cons_of_mem
    have h := ih (some x)
    cases xs with
    | nil => simpa using h
    | cons y ys => simpa [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (l:=y::ys) (by simp)] using h

/-- The original-chain predecessor field and the two source labels of
each visible coordinate, prior to writing the bridge field. -/
structure InputRows (I : Inputs) (loc : Point → ℕ) (h : Storage) : Prop where
  distinct : Set.InjOn loc (upperVertices I.points)
  chain : Stream h loc (I.visible.map (SourceTag.ofPoint I))
  previous : ∀ p ∈ I.visible, ∃ a, FingerTree.Code.read h (loc p) 8 = some (Publish.encode loc a) ∧
    Publish.Previous (upperVertices (I.side (chooseSide I p)).toFinset) p a

theorem initialize_bridge_fields (I : Inputs) (loc : Point → ℕ) (m : Memory) (rows : InputRows I loc m.heap)
    (cur : m.regs 0 = head loc (I.visible.map (SourceTag.ofPoint I)))
    (l : m.regs 1 = .nil) (r : m.regs 2 = .nil) (null : m.regs 3 = .nil) :
    ∃ n : Memory, ∃ c : (machine blocks).Call (At 0 m) (At 6 n),
      c.time ≤ 10*I.visible.length+1 ∧ c.space ≤ m.heap.keys.card ∧ n.heap.keys = m.heap.keys ∧
      Frame m.heap n.heap loc (I.visible.map (SourceTag.ofPoint I)) ∧
      ∃ R : Publish.Routing I n.heap, R.loc = loc ∧ R.source = chooseSide I := by
  let xs := I.visible.map (SourceTag.ofPoint I)
  have ord := upperChain_increasing I.points
  change I.visible.Pairwise _ at ord
  have distinct : (xs.map (loc ∘ SourceTag.point)).Nodup := by
    change ((I.visible.map _).map _).Nodup
    rw [List.map_map]
    change (List.map _ I.visible).Pairwise _
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ ord
    intro p q hp hq lt same
    exact lt.ne (congrArg Prod.fst (rows.distinct (mem_upperChain.mp hp) (mem_upperChain.mp hq) same))
  obtain ⟨n,done_⟩ := walk xs loc none m distinct rows.chain cur l r null
  obtain ⟨c,time,space⟩ := done_.run.call (halt blocks (b:=6) rfl rfl n)
  refine ⟨n,c,by simpa [xs] using time,space,done_.keys,done_.frame,⟨loc,chooseSide I,rows.distinct,?_,?_⟩,rfl,rfl⟩
  · intro p hp
    have blocks := Finset.mem_union.mp (upperVertices_subset _ (mem_upperChain.mp hp))
    by_cases left : p ∈ I.left
    · simp [Inputs.side,chooseSide,left]
    · simpa [Inputs.side,chooseSide,left] using (List.mem_toFinset.mp (blocks.resolve_left (by simpa using left)))
  · intro p hp
    obtain ⟨pre,post,cut⟩ := List.append_of_mem hp
    obtain ⟨prev,field,ok⟩ := rows.previous p hp
    have old := (done_.frame (loc p) 8 (.inr (by decide))).trans field
    obtain ⟨row,lookup,r1⟩ := fetch old
    let bridge := incoming (pre.getLast?.map (SourceTag.ofPoint I)) (SourceTag.ofPoint I p)
    have marks : xs = pre.map (SourceTag.ofPoint I) ++ SourceTag.ofPoint I p :: post.map (SourceTag.ofPoint I) := by
      simp [xs,cut]
    have traced := links_cut loc none (pre.map (SourceTag.ofPoint I)) (SourceTag.ofPoint I p) (post.map (SourceTag.ofPoint I))
    rw [←marks] at traced
    have placed := done_.table _ traced
    refine ⟨row,prev,bridge,lookup,r1,ok,?_,?_⟩
    · simpa [bridge,FingerTree.Code.read,lookup,SourceTag.ofPoint,List.getLast?_map] using placed
    · intro a
      rw [show bridge = _ from rfl,incoming_tag]
      constructor
      · rintro ⟨he,absent⟩
        have before := Publish.previous_of_cut cut
        rw [he] at before
        exact ⟨before,absent⟩
      · rintro ⟨adj,no⟩
        exact ⟨Publish.previous_unique (b:=some a) upperVertex_x_injective (Publish.previous_of_cut cut) adj,no⟩

end DCH.Merger.BridgeTable
