module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanBanks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open OracleArray CertRefine Set
open SplitterFast (fastSplitter)
variable {z : SiteData} {v : Loc} {pre post : List Loc} {back : Bool}

def keys (ks : List ℝ) (vs : List Loc) := ks.zip (vs.map fun a => Word.ptr a.cache)

def Cut (z : SiteData) (back : Bool) (target : Word) (vs : List Loc) :=
  z.keys.length = z.inner.length ∧ ∃ ks : List ℝ, ∃ pre suffix : SplitterIO.Entries, ∃ k : ℝ,
    z.entries = traversal back (pre ++ (k,target)::suffix) ∧
    (∀ row ∈ pre, row.2 ≠ target) ∧ target ≠ .nil ∧
    keys ks vs = traversal back suffix ∧ ks.length = vs.length ∧ vs.Sublist z.inner ∧
    (z.keys = Candidate.keys z.inner → ks = Candidate.keys vs)

private theorem off {ks : List ℝ} {vs : List Loc} (ne : ∀ a ∈ vs, a.cache ≠ v.cache) :
    ∀ row ∈ keys ks vs, row.2 ≠ .ptr v.cache := by
  intro row m eq
  have ptr := List.of_mem_zip m
  obtain ⟨a,ma,h⟩ := List.mem_map.mp ptr.2
  exact ne a ma (Word.ptr.inj (h.trans eq))

theorem split_keys (shape : z.inner = pre ++ v::post) (len : z.keys.length = z.inner.length) :
    ∃ a b k, z.entries = keys a pre ++ (k,Word.ptr v.cache)::keys b post ∧
      a.length = pre.length ∧ b.length = post.length ∧ z.keys = a ++ k::b := by
  rw [shape,List.length_append,List.length_cons] at len
  let a := z.keys.take pre.length
  let d := z.keys.drop pre.length
  have eq : z.keys = a ++ d := (List.take_append_drop ..).symm
  have la : a.length = pre.length := by simp [a,len]
  have ld : d.length = post.length + 1 := by simp [d,len]
  clear_value d
  cases d with
  | nil => simp at ld
  | cons k b =>
    refine ⟨a,b,k,?_,la,Nat.succ.inj ld,eq⟩
    rw [SiteData.entries,shape,eq,List.map_append,List.zip_append (by simpa using la)]
    rfl

theorem high_cut (shape : z.inner = pre ++ v::post) (len : z.keys.length = z.inner.length)
    (ne : ∀ a ∈ post, a.cache ≠ v.cache) : Cut z true (.ptr v.cache) pre := by
  obtain ⟨a,b,k,eq,la,_,whole⟩ := split_keys shape len
  refine ⟨len,a,(keys b post).reverse,(keys a pre).reverse,k,?_,?_,by simp,?_,la,by rw [shape];simp,?_⟩
  · simp [eq,traversal]
  · exact fun _ m => off ne _ (List.mem_reverse.mp m)
  · simp [traversal]
  intro canonical
  rw [whole,shape,Candidate.keys,List.map_append] at canonical
  have size : a.length = (Candidate.keys pre).length := by simp [Candidate.keys,la]
  exact (List.append_inj canonical size).1

theorem low_cut (shape : z.inner = pre ++ v::post) (len : z.keys.length = z.inner.length)
    (ne : ∀ a ∈ pre, a.cache ≠ v.cache) : Cut z false (.ptr v.cache) post := by
  obtain ⟨a,b,k,eq,la,lb,whole⟩ := split_keys shape len
  refine ⟨len,b,keys a pre,keys b post,k,eq,off ne,by simp,rfl,lb,?_,?_⟩
  · rw [shape];exact (List.Sublist.cons _ (List.Sublist.refl _)).trans (List.sublist_append_right ..)
  intro canonical
  rw [whole,shape,Candidate.keys,List.map_append] at canonical
  have size : a.length = (Candidate.keys pre).length := by simp [Candidate.keys,la]
  exact (List.cons.inj (List.append_inj canonical size).2).2

end DCH.Unified.Merger.TwoPhaseEngine.Contact
