module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Program
import Mathlib.Tactic

/-! Locate the cut in traversal order. Keys are taken from the original
splitter so that virtual vertices keep their assigned keys. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open scoped Classical

def kept (back : Bool) (pre post : List Loc) := if back then pre else post

def keys (z : SiteData) (back : Bool) (n : ℕ) :=
  if back then z.keys.take n else z.keys.drop (n+1)

def entries (ks : List ℝ) (vs : List Loc) := ks.zip (vs.map fun v => Word.ptr v.cache)

variable {z : SiteData} {pre post : List Loc} {v : Loc} {back : Bool}

theorem shape (eq : z.inner = pre ++ v::post) (len : z.keys.length = z.inner.length) :
    ∃ a b k, z.keys = a ++ k::b ∧ a.length = pre.length ∧ b.length = post.length ∧
      z.entries = entries a pre ++ (k,Word.ptr v.cache)::entries b post := by
  rw [eq,List.length_append,List.length_cons] at len
  let a := z.keys.take pre.length
  let d := z.keys.drop pre.length
  have whole : z.keys = a ++ d := (List.take_append_drop ..).symm
  have la : a.length = pre.length := by simp [a,len]
  have ld : d.length = post.length+1 := by simp [d,len]
  clear_value d
  cases d with
  | nil => simp at ld
  | cons k b =>
    refine ⟨a,b,k,whole,la,Nat.succ.inj ld,?_⟩
    rw [SiteData.entries,eq,whole,List.map_append,List.zip_append (by simpa using la)]
    rfl

theorem splitAt (back : Bool) (eq : z.inner = pre ++ v::post)
    (len : z.keys.length = z.inner.length) (unique : (z.inner.map Loc.cache).Nodup) :
    let vs := kept back pre post
    let ks := keys z back pre.length
    ks.length = vs.length ∧ vs.Sublist z.inner ∧
      (z.keys = Candidate.keys z.inner → ks = Candidate.keys vs) ∧
      ∃ removed rest : CertRefine.SplitterIO.Entries, ∃ k : ℝ,
        z.entries = traversal back (removed ++ (k,Word.ptr v.cache)::rest) ∧
        (∀ row ∈ removed, row.2 ≠ .ptr v.cache) ∧
        entries ks vs = traversal back rest := by
  intro vs ks
  obtain ⟨a,b,k,whole,la,lb,seq⟩ := shape eq len
  have ab : ks = if back then a else b := by
    dsimp only [ks,keys]
    rw [whole,←la]
    cases back <;> simp
  have canon (h : z.keys = Candidate.keys z.inner) : ks = Candidate.keys vs := by
    rw [whole,eq,Candidate.keys,List.map_append] at h
    obtain ⟨l,r⟩ := List.append_inj h (by simpa using la)
    rw [ab]
    cases back
    · exact (List.cons.inj r).2
    exact l
  have off {xs : List Loc} {ys : List ℝ} (ne : v.cache ∉ xs.map Loc.cache)
      (row) (m : row ∈ entries ys xs) : row.2 ≠ .ptr v.cache := by
    obtain ⟨u,mu,ptr⟩ := List.mem_map.mp (List.of_mem_zip m).2
    exact fun e => ne (List.mem_map.mpr ⟨u,mu,Word.ptr.inj (ptr.trans e)⟩)
  rw [eq,List.map_append,List.map_cons,List.nodup_append] at unique
  refine ⟨?_,?_,canon,?_⟩
  · rw [ab]; cases back <;> [exact lb; exact la]
  · rw [eq]
    cases back
    · exact (List.Sublist.cons _ (List.Sublist.refl _)).trans (List.sublist_append_right ..)
    exact List.sublist_append_left ..
  rw [ab]
  cases back
  · exact ⟨entries a pre,entries b post,k,seq,off
      (fun m => unique.2.2 _ m _ List.mem_cons_self rfl),rfl⟩
  refine ⟨(entries b post).reverse,(entries a pre).reverse,k,by simp [seq,traversal],
    fun row m => off (List.nodup_cons.mp unique.2.1).1 row (List.mem_reverse.mp m),?_⟩
  simp [traversal,vs,kept]

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
