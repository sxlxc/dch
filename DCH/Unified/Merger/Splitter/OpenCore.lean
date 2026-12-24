module
public import DCH.Unified.Merger.FingerTree24Mut
public import DCH.Machine.RegisterBank
public import DCH.Splitter.Public
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical

/-- Registers 24 and 25 cache the two fingers, 26 the size, 27 nil and 28 one.
The last three caller registers survive all calls to the mutation code. -/
abbrev Mem := Store 32 10
abbrev Code := Routine 32 10
abbrev Micro := Step 32 10

def firstPtr (xs : List Item) := optPtr (xs.head?.map Item.addr)
def lastPtr (xs : List Item) := optPtr (xs.getLast?.map Item.addr)

inductive OpenShape : Word → List Item → ℕ → Rows → Prop
  | empty : OpenShape .nil [] 0 ∅
  | live {r xs p h} (model : Tree24Model r xs p h) : OpenShape (.ptr r) xs p h

structure OpenTreeRep (s : Mem) (xs : List Item) (phi : ℕ) (owned frame : Rows) : Prop where
  shape : OpenShape (s.reg 0) xs phi owned
  heap : s.heap = owned ∪ frame
  disj : owned.Disjoint frame
  left : s.reg 24 = firstPtr xs
  right : s.reg 25 = lastPtr xs
  count : s.reg 26 = .scalar xs.length
  null : s.reg 27 = .nil
  unit : s.reg 28 = .scalar 1

variable {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}

theorem OpenTreeRep.card_le (a : OpenTreeRep s xs p h f) :
    h.keys.card ≤ 2 * xs.length := by
  generalize hr : s.reg 0 = r at *
  have b := a.shape
  rw [hr] at b
  cases b with
  | empty => simp
  | live m => exact m.card_le

theorem OpenTreeRep.size_le (a : OpenTreeRep s xs p h f) :
    s.size ≤ f.keys.card + 2 * xs.length := by
  rw [Store.size,a.heap,rows_union_card a.disj]
  have := a.card_le
  omega

theorem OpenTreeRep.tree (a : OpenTreeRep s xs p h f) (ne : xs ≠ []) :
    ∃ r l u, s.reg 0 = .ptr r ∧ s.reg 24 = .ptr l ∧ s.reg 25 = .ptr u ∧
      Tree24Model r xs p h ∧ Tree24Rep r l u (xs.map fun i => (i.key,i.payload)) p h := by
  have b := a.shape
  generalize hr : s.reg 0 = w at b
  cases b with
  | empty => contradiction
  | live m =>
    refine ⟨_,_,_,rfl,?_,?_,m,m.toTree24Rep⟩
    · rw [a.left,firstPtr,List.head?_eq_some_head ne]; rfl
    · rw [a.right,lastPtr,List.getLast?_eq_getLast_of_ne_nil ne]; rfl

theorem OpenTreeRep.sorted (a : OpenTreeRep s xs p h f) :
    (xs.map Item.key).Pairwise (· < ·) := by
  by_cases ne : xs = []
  · simp [ne]
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,sorted,_⟩,_⟩ := a.tree ne
  exact sorted

def OpenTreeRep.logical (a : OpenTreeRep s xs p h f) : TreeSplitter.Open ℝ :=
  TreeSplitter.ofList _ a.sorted

theorem OpenTreeRep.items (a : OpenTreeRep s xs p h f) :
    a.logical.items = xs.map Item.key := TreeSplitter.ofList_items _ _

theorem OpenTreeRep.lookup (a : OpenTreeRep s xs p h f) {i : Item} (hi : i ∈ xs) :
    ∃ row, s.heap.lookup i.addr = some row ∧ row lowField = .scalar i.key ∧
      row payloadField = i.payload := by
  obtain ⟨_,_,_,_,_,_,⟨_,t,_,eq,_,_,_,stored,_⟩,_⟩ := a.tree (List.ne_nil_of_mem hi)
  obtain ⟨_,row,lk,_,_,_,_,_,key,_,pay⟩ :=
    t.item_stored_of_mem_inOrder stored i (eq.symm ▸ hi)
  rw [a.heap]
  exact ⟨row,lookup_union_owned lk,key,pay⟩

theorem OpenTreeRep.links (a : OpenTreeRep s xs p h f) :
    DLLAt s.heap (xs.map Item.addr) := by
  by_cases ne : xs = []
  · simp [ne,DLLAt]
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,eq,_,_,_,_,dll,_⟩,_⟩ := a.tree ne
  rw [eq] at dll
  rw [a.heap]
  exact dll.congr (fun _ _ r lk => ⟨r,lookup_union_owned lk,rfl,rfl⟩)

theorem bank24 {P : Prog24} {t : Store24} {w peak : ℕ}
    (run : P.Runs (s.base (R:=24) (K:=8)) t w peak) :
    ∃ u : Mem, (P.bank 8).Runs s u w peak ∧ u.heap = t.heap ∧
      u.reg 0 = t.reg rRoot ∧ u.reg 1 = t.reg rItem ∧
      ∀ i : Fin 32, 24 ≤ i.val → u.reg i = s.reg i := by
  have br := P.bank_runs (s.extra (R:=24) (K:=8)) run
  rw [Store.extend_base] at br
  refine ⟨_,br,rfl,?_,?_,?_⟩
  · exact Fin.addCases_left (motive:=fun _ => Word) (left:=t.reg) (right:=s.extra (R:=24) (K:=8)) rRoot
  · exact Fin.addCases_left (motive:=fun _ => Word) (left:=t.reg) (right:=s.extra (R:=24) (K:=8)) rItem
  · intro i hi
    let j : Fin 8 := ⟨i.val-24,by omega⟩
    have e : i = Fin.natAdd 24 j := Fin.ext (by simp [j];omega)
    rw [e]
    exact Fin.addCases_right (motive:=fun _ => Word) (left:=t.reg) (right:=s.extra (R:=24) (K:=8)) j

private theorem framedLevels {r : ℕ} {ls : List (List ℕ)}
    (a : LevelsReclaimable r h ls) : LevelsReclaimable r (h ∪ f) ls := by
  refine ⟨a.1,fun l hl => ⟨(a.2.1 l hl).1,?_⟩,?_,a.2.2.2⟩
  · have sp := (a.2.1 l hl).2
    clear hl
    induction l with
    | nil => trivial
    | cons x l ih =>
      obtain ⟨⟨row,lk,eq⟩,tail⟩ := sp
      exact ⟨⟨row,lookup_union_owned lk,eq⟩,ih tail⟩
  · intro l m adj x xs y ys e d
    obtain ⟨row,lk,rest⟩ := a.2.2.1 l m adj x xs y ys e d
    exact ⟨row,lookup_union_owned lk,rest⟩

private theorem levelCount (ls : List (List ℕ)) (a : ∀ l ∈ ls, l ≠ []) :
    ls.length ≤ ls.flatten.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have := ih (fun m hm => a m (by simp [hm]))
    have := List.length_pos_of_ne_nil (a l (by simp))
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

/-- The first horizontal spine consists of the items themselves. -/
def reclaimTreeRoutine : Routine 10 10 :=
  Routine.seq reclaimGuard (Assignment.routine (.clear reclaimNull) 10)
    (Routine.branch (.equal reclaimRoot reclaimNull) (.skip 10 10) reclaim)

theorem reclaimTreeRoutine_runs {u : Store 10 10} (a : OpenShape (u.reg reclaimRoot) xs p h)
    (head : u.reg reclaimHead = firstPtr xs) (heap : u.heap = h ∪ f) (disj : h.Disjoint f) :
    ∃ t, reclaimTreeRoutine.Runs u t (22*h.keys.card+11) u.size ∧ t.heap = f := by
  let v := u.put reclaimNull .nil
  have ini : (Assignment.routine (.clear reclaimNull) 10).Runs u v 1 u.size :=
    Assignment.runs rfl
  have rr : v.reg reclaimRoot = u.reg reclaimRoot := by simp [v,Store.put,Function.update_of_ne (by decide : reclaimRoot ≠ reclaimNull)]
  have nn : v.reg reclaimNull = .nil := by simp [v,Store.put]
  have hh : v.reg reclaimHead = firstPtr xs :=
    by simp [v,Store.put,Function.update_of_ne (by decide : reclaimHead ≠ reclaimNull),head]
  generalize eq : u.reg reclaimRoot = root at a
  rw [eq] at rr
  have sz : v.size = u.size := rfl
  cases a with
  | empty =>
    have br := Routine.branch_runs (P:=Routine.skip 10 10) (Q:=reclaim)
      (c:=.equal reclaimRoot reclaimNull) (b:=true) (s:=v)
      (by simp [Comparison.target,rr,nn]) (Routine.skip_runs v)
    exact ⟨v,(Routine.seq_runs reclaimGuard ini br).mono (by omega) (by simp [sz]),
      by change u.heap = f; simpa using heap⟩
  | @live r _ _ _ m =>
    obtain ⟨l,hl⟩ : ∃ l, xs.head?.map Item.addr = some l :=
      ⟨_,by rw [List.head?_eq_some_head m.nonempty];rfl⟩
    obtain ⟨ls,tail,hfirst,keys,levels⟩ := m.toLevelsReclaimable hl
    have sp : LevelsReclaimable r v.heap ls := by
      change LevelsReclaimable r u.heap ls
      rw [heap]; exact framedLevels levels
    rw [firstPtr,hl] at hh
    obtain ⟨t,run,out⟩ := reclaim_framed_runs r l ls v h f sp ⟨tail,hfirst⟩ rr hh heap disj keys
    have br := Routine.branch_runs (P:=Routine.skip 10 10) (Q:=reclaim)
      (c:=.equal reclaimRoot reclaimNull) (b:=false) (s:=v)
      (by simp [Comparison.target,rr,nn]) run
    have := levelCount ls (fun l hl => (levels.2.1 l hl).1)
    exact ⟨t,(Routine.seq_runs reclaimGuard ini br).mono
      (by rw [keys,List.toFinset_card_of_nodup levels.1];omega) (by simp [sz]),out⟩

end DCH.Unified.Merger.Splitter
