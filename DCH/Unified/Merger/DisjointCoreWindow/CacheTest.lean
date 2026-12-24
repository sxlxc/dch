module
public import DCH.Unified.Merger.DisjointCoreWindow.EarlyMark
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}
open FingerTree24Mut (Step)

def Uses (x : Data) (a : Anchors) :=
  ∃ c ∈ x.cuts a.pivot.side, c.left = a.pivot ∨ c.right = a.pivot

def matchesEnd (x : Data) (q : Loc) (east : Bool) (p : Loc) :=
  ∃ c ∈ linkedCut x q, (if east then c.right.cache else c.left.cache) = p.cache

theorem separate_points {c : Cut} {q : Loc} (graph : Graph x r h)
    (mc : c ∈ x.cuts b) (mq : q ∈ x.all) :
    c.left.cache ≠ q.cache ∧ c.right.cache ≠ q.cache := by
  have off := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp graph.unique).2).1).2.2
  have ne (i) (m : i ∈ c.ids) := (off _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem mq))) i (List.mem_flatMap.mpr ⟨_,Cut.both mc,m⟩)).symm
  exact ⟨ne _ (by simp [Cut.ids]),ne _ (by simp [Cut.ids])⟩

theorem no_borrow (graph : Graph x r h) (mp : a.pivot ∈ x.all) : ¬ Uses x a := by
  rintro ⟨c,mc,l|r⟩
  · exact (separate_points graph mc mp).1 (congrArg Loc.cache l)
  exact (separate_points graph mc mp).2 (congrArg Loc.cache r)

theorem uses_iff {τ : Params} {A : Inputs} {U : Finset Point} {view : SpliceView}
    (tst : TestCase x b a lo hi τ A U view) (graph : Graph x r h) (_legal : A.Legal) :
    Uses x a ↔ matchesEnd x lo true a.pivot ∨ matchesEnd x hi false a.pivot := by
  have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  have ml := tst.lane (by simp : lo ∈ [lo,a.pivot,hi])
  have mr := tst.lane (by simp : hi ∈ [lo,a.pivot,hi])
  refine iff_of_false (no_borrow graph (inAll mp)) ?_
  rintro (⟨c,mc,eq⟩|⟨c,mc,eq⟩)
  · exact (separate_points graph (linked_mem graph ml mc) (inAll mp)).2 eq
  exact (separate_points graph (linked_mem graph mr mc) (inAll mp)).1 eq

def testEnd (i : Fin 124) (east : Bool) : Step 124 10 :=
  .ifEq i 8 .skip (.seq (.read i (if east then 1 else 0) 2)
    (.ifEq 2 1 (.copy 1 6) .skip))

def EndRead (s : State) (x : Data) (q : Loc) (i : Fin 124) :=
  s.reg i = optPtr q.shortcut ∧ ∀ c ∈ linkedCut x q,
    ∃ row, s.heap.lookup c.addr = some row ∧ row 0 = .ptr c.left.cache ∧ row 1 = .ptr c.right.cache

theorem testEnd_exec {s : State} {i : Fin 124} {q p : Loc}
    (rd : EndRead s x q i) (graph : Graph x r h) (m : q ∈ x.all)
    (nil : s.reg 8 = .nil) (key : s.reg 1 = .ptr p.cache) (east : Bool) :
    ∃ t, (testEnd i east).exec s = some t ∧ t.heap = s.heap ∧
      (∀ j, j ≠ 2 → j ≠ 6 → t.reg j = s.reg j) ∧
      t.reg 6 = if matchesEnd x q east p then .ptr p.cache else s.reg 6 := by
  have port := rd.1.trans (choice_word graph m).symm
  cases e : linkedCut x q with
  | none =>
    simp [choiceOf,e,word,optPtr] at port
    exact ⟨s,by simp [testEnd,Step.exec,port,nil],rfl,fun _ _ _ => rfl,by simp [matchesEnd,e]⟩
  | some c =>
    obtain ⟨row,lk,l,r⟩ := rd.2 c e
    simp [choiceOf,e,word,optPtr] at port
    let v := if east then c.right.cache else c.left.cache
    have at_ : row (if east then 1 else 0) = .ptr v := by cases east <;> assumption
    let u := s.put 2 (.ptr v)
    refine ⟨if v = p.cache then u.put 6 (.ptr p.cache) else u,?_,?_,?_,?_⟩
    · by_cases same : v = p.cache <;>
        simp +decide [testEnd,Step.exec,port,nil,lk,at_,Store.put,key,u,same]
    · split <;> rfl
    · intro j a b;split <;> simp [u,Store.put,a,b]
    have iff : matchesEnd x q east p ↔ v = p.cache := by
      constructor
      · rintro ⟨d,md,val⟩
        obtain rfl := Option.some.inj (e.symm.trans md)
        exact val
      exact fun eq => ⟨c,e,eq⟩
    simp only [iff]
    split <;> simp [u,Store.put]

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
