module

public import DCH.Unified.Merger.CertRefine.Load
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical PerturbCmp
open DCH.JoinDelete.Physical (Directory)
open DCH.Unified.JoinDelete ScanSafety
open FingerTree24Mut (Step)
open scoped Classical

variable {d : Directory} {I : Inputs} {A B out : List Cell} {a b frame : Rows 10}

theorem Loaded.chains (h : Loaded d I A B a) (dis : a.Disjoint frame)
    (dir : DirStored10 d frame I.points) :
    Chain (project (a ∪ frame)) 1 A ∧ Chain (project (a ∪ frame)) 1 B ∧
    Links a.keys (project (a ∪ frame)) := by
  obtain ⟨_,_,_,_,bs,inc⟩ := h.info
  have all := extendDir dis dir
  refine ⟨?_,?_,?_⟩
  · obtain ⟨l,r,rfl,sep,x,_⟩ := h.parts
    refine chain_project all x.based (fun c m => (inc c (List.mem_append_left _ m)).2)
      (x.source ?_)
    intro i mi
    have il := Finmap.mem_keys.mp mi
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr il)),
      Finmap.lookup_union_right (fun m => sep _ m il)]
  · obtain ⟨l,r,rfl,_,_,y⟩ := h.parts
    refine chain_project all y.based (fun c m => (inc c (List.mem_append_right _ m)).2)
      (y.source ?_)
    intro i mi
    have ir := Finmap.mem_keys.mp mi
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl ir)),Finmap.lookup_union_left ir]
  · intro i mi r l f hf
    rw [project,Barrier.projectN_lookup,Finmap.lookup_union_left (Finmap.mem_keys.mp mi),
      Option.map_eq_some_iff] at l
    obtain ⟨u,rd,rfl⟩ := l
    rcases hf with rfl | rfl | rfl
    · exact (h.fields rd).1 1 (.inl rfl)
    · exact (h.fields rd).1 5 (.inr (.inl rfl))
    · exact (h.fields rd).1 6 (.inr (.inr rfl))

theorem Loaded.closed (h : Loaded d I A B a) (chg : Changed a b)
    {i : ℕ} {q : Row} (rd : b.lookup i = some q) (f : Fin 10)
    (j : ℕ) (ptr : q f = .ptr j) :
    j ∈ b.keys ∨ ∃ p ∈ I.points, j = d.base p := by
  have m : i ∈ b.keys := Finmap.mem_of_lookup_eq_some rd
  rw [chg.1] at m ⊢
  obtain ⟨r,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  obtain ⟨u,lu,eq,five,six⟩ := chg.2 _ _ l
  obtain rfl := Option.some.inj (rd.symm.trans lu)
  by_cases h5 : f = 5
  · subst f; exact .inl (five _ ptr)
  by_cases h6 : f = 6
  · subst f; exact .inl (six _ ptr)
  rw [eq _ h5 h6] at ptr
  exact (h.fields l).2 f j ptr

theorem Loaded.base (h : Loaded d I A B a) (chg : Changed a b) {c : Cell}
    (m : c ∈ A ++ B) : ∃ r, b.lookup c.addr = some r ∧ r 0 = .ptr (d.base c.point) := by
  have same := h.info.2.2.2.2.1 c m
  have old : ∃ q, a.lookup c.addr = some q ∧ q 0 = .ptr c.base := by
    obtain ⟨l,r,rfl,dis,x,y⟩ := h.parts
    rcases List.mem_append.mp m with hl | hr
    · obtain ⟨_,_,rd,_⟩ := x.rows c hl
      exact ⟨_,under dis rd,by simp [locatorRow]⟩
    · obtain ⟨_,_,rd,_⟩ := y.rows c hr
      exact ⟨_,(Finmap.lookup_union_left (Finmap.mem_keys.mp (y.mem hr))).trans rd,
        by simp [locatorRow]⟩
  obtain ⟨q,l,bq⟩ := old
  obtain ⟨r,rd,fields,_⟩ := chg.2 _ _ l
  exact ⟨r,rd,by rw [fields 0 (by decide) (by decide),bq,same]⟩

def table (out : List Cell) : LocatorTable where
  locate p := if h : ∃ c ∈ out, c.point = p then h.choose.addr else 0
  deref i := if h : ∃ c ∈ out, c.addr = i then some h.choose.point else none

theorem table_named (vis : out.map Cell.point = I.visible) :
    ∀ c ∈ out, c.addr = (table out).locate c.point := by
  intro c m
  have h : ∃ x ∈ out, x.point = c.point := ⟨c,m,rfl⟩
  have nd : (out.map Cell.point).Nodup := vis.symm ▸ Tie.Book.nodup I
  simp only [table,dite_eq_left h]
  rw [List.inj_on_of_nodup_map nd h.choose_spec.1 m h.choose_spec.2]

theorem table_valid (vis : out.map Cell.point = I.visible) (sub : out ⊆ A ++ B)
    (unique : MergeMachine.Unique (A ++ B)) : (table out).Valid I := by
  intro p m
  rw [← vis,List.mem_map] at m
  obtain ⟨c,hc,rfl⟩ := m
  rw [← table_named vis c hc]
  have h : ∃ x ∈ out, x.addr = c.addr := ⟨c,hc,rfl⟩
  simp only [table,dite_eq_left h]
  rw [List.inj_on_of_nodup_map unique (sub h.choose_spec.1) (sub hc) h.choose_spec.2]

def directoryRow (l r visible : Word) : Row :=
  Function.update (Function.update (Function.update (fun _ => .nil) 0 l) 1 r) 2 visible

def publish : Step 16 10 :=
  .seqList [.alloc 9,.write 9 0 11,.write 9 1 10,.write 9 2 1,.copy 1 0]

theorem publish_runs (s : Mem) (heap : s.heap = b ∪ frame) (dis : b.Disjoint frame)
    (l : s.reg 11 = head A) (r : s.reg 10 = head B) (v : s.reg 1 = head out) :
    ∃ t i, (publish.toRoutine 8).Runs s t 9 (s.size+1) ∧
      t.heap = b.insert i (directoryRow (head A) (head B) (head out)) ∪ frame ∧
      i ∉ b ∧ (b.insert i (directoryRow (head A) (head B) (head out))).Disjoint frame ∧
      t.reg 9 = .ptr i ∧ t.reg 0 = head out := by
  let i := s.heap.keys.sup Nat.succ
  let row := directoryRow (head A) (head B) (head out)
  let t : Mem := ⟨Function.update (Function.update s.reg 9 (.ptr i)) 0 (head out),
    s.heap.insert i row⟩
  have ev : publish.exec s = some t := by
    simp [publish,Step.seqList,Step.exec,Store.put,t,row,directoryRow,i,l,r,v]
  have no : i ∉ s.heap := fresh_notMem_heap _
  rw [heap,Finmap.mem_union,not_or] at no
  refine ⟨t,i,(Step.sound _ _ ev).1,?_,no.1,rows_disjoint_insert_left dis no.2,
    by simp [t],by simp [t]⟩
  change s.heap.insert i row = _
  rw [heap,rows_insert_union no.2]

/-- The directory stores both complete source lists and the visible chain.
Field 5 gives the upper edges, including transitions between source tags.
Field 6 is the descending merge thread. -/
structure CoreRep (d : Directory) (root : ℕ) (I : Inputs) (loc : LocatorTable)
    (owned : Rows 10) : Prop where
  graph : ∃ A B out a b, Loaded d I A B a ∧ Changed a b ∧
    out ⊆ A ++ B ∧ out.map Cell.point = I.visible ∧ loc = table out ∧
    root ∉ b ∧ owned = b.insert root (directoryRow (head A) (head B) (head out)) ∧
    Copy.Source owned (.report 5) out
  bases : (∀ p ∈ I.points, d.base p ∉ owned.keys) ∧ Set.InjOn d.base (↑I.points : Set Point)

namespace CoreRep
variable {root : ℕ} {loc : LocatorTable} {owned : Rows 10}

theorem valid_loc (h : CoreRep d root I loc owned) : loc.Valid I := by
  obtain ⟨_,_,_,_,_,loaded,_,sub,vis,rfl,_⟩ := h.graph
  exact table_valid vis sub loaded.info.2.2.2.1

theorem live_space (h : CoreRep d root I loc owned) :
    owned.keys.card = 2 * (I.left.length + I.right.length) + 1 := by
  obtain ⟨_,_,_,_,_,loaded,chg,_,_,_,free,rfl,_⟩ := h.graph
  rw [keys_insert_card_of_notMem _ (fun m => free (Finmap.mem_keys.mp m)),chg.1,loaded.info.2.2.1]

theorem locator_base (h : CoreRep d root I loc owned) :
    ∀ p ∈ I.visible, ∃ r, owned.lookup (loc.locate p) = some r ∧ r 0 = .ptr (d.base p) := by
  obtain ⟨_,_,_,_,_,loaded,chg,sub,vis,rfl,free,rfl,_⟩ := h.graph
  intro p m
  rw [← vis,List.mem_map] at m
  obtain ⟨c,hc,rfl⟩ := m
  obtain ⟨r,l,b⟩ := loaded.base chg (sub hc)
  have ne : c.addr ≠ root := fun eq => free (eq ▸ Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some l))
  rw [← table_named vis c hc,Finmap.lookup_insert_of_ne _ ne]
  exact ⟨r,l,b⟩

theorem closed_ptrs (h : CoreRep d root I loc owned) :
    ∀ i r, owned.lookup i = some r → ∀ f : Fin 10, ∀ j, r f = .ptr j →
      j ∈ owned.keys ∨ ∃ p ∈ I.points, j = d.base p := by
  obtain ⟨X,Y,Z,a,b,loaded,chg,sub,_,_,_,rfl,_⟩ := h.graph
  intro i r rd f j ptr
  rw [keys_insert_eq]
  by_cases eq : i = root
  · subst i
    rw [Finmap.lookup_insert] at rd
    obtain rfl := Option.some.inj rd
    left; apply Finset.mem_insert_of_mem; rw [chg.1]
    have one {xs : List Cell} (inc : xs ⊆ X ++ Y) (w : head xs = .ptr j) : j ∈ a.keys := by
      obtain ⟨c,m,rfl⟩ := List.mem_map.mp (head_mem w)
      exact (loaded.info.2.2.2.2.2 c (inc m)).1
    fin_cases f <;> simp [directoryRow] at ptr
    · exact one (List.subset_append_left ..) ptr
    · exact one (List.subset_append_right ..) ptr
    exact one sub ptr
  rw [Finmap.lookup_insert_of_ne _ eq] at rd
  exact (loaded.closed chg rd f j ptr).imp_left Finset.mem_insert_of_mem
end CoreRep
end DCH.Unified.Merger.CertRefine
