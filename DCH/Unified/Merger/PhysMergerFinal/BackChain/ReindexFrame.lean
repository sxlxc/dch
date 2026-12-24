module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Frame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.Reindex
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore
open DisjointCoreCreate.Incident (Read)
open TieBookWrapper (Heap)
open PhysMergerFinal.BackChain
open scoped Classical

def lineRows (l : Line) : Finset ℕ :=
  {l.addr} ∪ (l.hitA.toList.flatMap fun a => [a.cache,a.addr]).toFinset

def endRows (b : BoundRec) : Finset ℕ :=
  insert b.addr (if b.kind = .established then insert b.vertex.addr (b.line.toFinset.biUnion lineRows) else ∅)

def siteRows (z : SiteData) : Finset ℕ :=
  insert z.addr (endRows z.lo ∪ endRows z.hi)

def updateRows (us : List Update) : Finset ℕ := (us.map Update.row).toFinset

def readRows (ss : List SiteData) (us : List Update) : Finset ℕ :=
  ss.toFinset.biUnion siteRows ∪ updateRows us

private theorem updateRows_append (l r : List Update) :
    updateRows (l++r) = updateRows l ∪ updateRows r := by simp [updateRows]

theorem apply_agrees {h g : Heap} {xs : Finset ℕ} (a : Agrees h g xs) (us : List Update) :
    Agrees (apply h us) (apply g us) xs := by
  induction us generalizing h g with
  | nil => exact a
  | cons u us ih => exact ih (a.update (some u.row) u.field (.ptr u.site))

private theorem origin_move {h g : Heap} {z : SiteData} {high : Bool} {us : List Update}
    (a : origin h z high us) {xs : Finset ℕ} (keep : Agrees h g xs)
    (sites : siteRows z ⊆ xs) (updates : updateRows us ⊆ xs) : origin g z high us := by
  let b := z.endAt high
  have endSub : endRows b ⊆ siteRows z := by
    intro i hi
    cases high
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)
  have site := sites (show z.addr ∈ siteRows z by simp [siteRows])
  have endpoint := sites (endSub (show b.addr ∈ endRows b by simp [endRows]))
  obtain ⟨one,two,tail⟩ := a
  refine ⟨keep.read site one,keep.read endpoint two,?_⟩
  by_cases est : (z.endAt high).kind = .established
  · simp only [ite_eq_left est] at tail ⊢
    obtain ⟨v,i,rd,live,rfl⟩ := tail
    have vertex := sites (endSub (show b.vertex.addr ∈ endRows b by simp [endRows,b,est]))
    exact ⟨keep.read endpoint v,i,keep.read vertex rd,keep.mem (updates (by simp [updateRows])) live,rfl⟩
  · simpa only [ite_eq_right est] using tail

private theorem space_move {h g : Heap} {f : Fin 4 → Fin 10} {i w : ℕ} {us : List Update}
    (a : Space h f i w us) {xs : Finset ℕ} (keep : Agrees h g xs) (sub : updateRows us ⊆ xs) :
    Space g f i w us := by
  obtain ⟨r,ls,lk,row,n,rfl⟩ := a
  exact ⟨r,ls,(keep _ (sub (by simp [updateRows]))).trans lk,row,n,rfl⟩

private theorem route_move {h g : Heap} {l : Line} {b : Loc} {w : ℕ} {us : List Update}
    (a : Route h l b w us) {xs : Finset ℕ} (keep : Agrees h g xs)
    (line : lineRows l ⊆ xs) (updates : updateRows us ⊆ xs) : Route g l b w us := by
  refine ⟨a.1,keep.read (line (by simp [lineRows])) a.2.1,?_⟩
  have step := a.2.2
  cases e : l.route with
  | none =>
    rw [e] at step
    obtain ⟨v,vh,rd,cache,i,loc,space⟩ := step
    have he : l.hitA = some v := vh
    have vc : v.cache ∈ lineRows l := by simp [lineRows, he]
    have va : v.addr ∈ lineRows l := by simp [lineRows, he]
    exact ⟨v,vh,keep.read (line (by simp [lineRows])) rd,keep.read (line vc) cache,i,
      keep.read (line va) loc,space_move space keep updates⟩
  | some i =>
    rw [e] at step
    exact space_move step keep updates

private theorem facing_move {h g : Heap} {z : SiteData} {high : Bool} {us : List Update}
    (a : Facing h z high us) {xs : Finset ℕ} (keep : Agrees h g xs)
    (sites : siteRows z ⊆ xs) (updates : updateRows us ⊆ xs) : Facing g z high us := by
  let b := z.endAt high
  have endSub : endRows b ⊆ siteRows z := by
    intro i hi
    cases high
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)
  have site := sites (show z.addr ∈ siteRows z by simp [siteRows])
  have endpoint := sites (endSub (show b.addr ∈ endRows b by simp [endRows]))
  obtain ⟨one,two,tail⟩ := a
  refine ⟨keep.read site one,keep.read endpoint two,?_⟩
  by_cases est : (z.endAt high).kind = .established
  · simp only [ite_eq_left est] at tail ⊢
    obtain ⟨l,lm,rd,hit,rr⟩ := tail
    have line : lineRows l ⊆ xs := by
      intro i m
      apply sites (endSub _)
      rw [endRows, show b.kind = .established from est, ite_eq_left rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨l,(show l ∈ b.line.toFinset by simpa [b] using lm),m⟩))
    refine ⟨l,lm,keep.read endpoint rd,keep.read (line (by simp [lineRows])) hit,?_⟩
    cases e : l.hitB with
    | none => simpa only [e] using rr
    | some v => exact route_move (by simpa only [e] using rr) keep line updates
  · simpa only [ite_eq_right est] using tail

theorem Writes.frame {h g : Heap} {z : SiteData} {high : Bool} {us : List Update} {xs : Finset ℕ}
    (a : Writes h z high us) (keep : Agrees h g xs) (site : siteRows z ⊆ xs)
    (updates : updateRows us ⊆ xs) : Writes g z high us := by
  obtain ⟨os,hs,rfl,one,two⟩ := a
  rw [updateRows_append] at updates
  exact ⟨os,hs,rfl,origin_move one keep site (Finset.subset_union_left.trans updates),
    facing_move two (apply_agrees keep os) site (Finset.subset_union_right.trans updates)⟩

end DCH.Unified.Merger.DisjointCoreBack.Reindex
