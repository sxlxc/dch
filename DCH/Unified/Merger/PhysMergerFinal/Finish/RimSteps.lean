module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedRebuild
public import DCH.Unified.Merger.DisjointCoreBack.Rim
import Mathlib.Tactic

/-! The sewn edges of a padded hull replace exactly the old two pivot edges. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace IndexedHull

open Hull (Edge Field PointAt Frame)
variable {x : Data} {j : Bypasses} {s : Mem} {h f g : Heap} {a b c : ℕ}
  {es : List Edge} {zs : List Job}

open PerturbCmp
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {I J : Inputs} {H : Finset Point} {u : Point → ℕ} {t : Params} {l r : Loc}
  {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point} {o : OwnerRec}
  {root : ℕ} {y : Data}
  {tab : IncidentTable} {i : IncidentRec}

open TieBookWrapper (values delivered)
open DCH.JoinDelete.Physical (Directory)


variable {l₀ r₀ m xs : List ℕ} {n : ℕ}
def prior (xs : List ℕ) (n : ℕ) :=
  if n ∈ xs then prev xs (xs.idxOf n) else Word.nil
def afterWord (xs : List ℕ) (n : ℕ) :=
  if n ∈ xs then next xs (xs.idxOf n) else Word.nil

theorem links_eq {w : Loc} {l r : Word} :
    x.hullLinks w l r ↔
    l = prior (x.hull.map Loc.addr) w.addr ∧ r = afterWord (x.hull.map Loc.addr) w.addr := by
  unfold Data.hullLinks prior afterWord; dsimp only; split <;> simp_all

theorem words (nd : xs.Nodup) (pos : xs = l₀ ++ n :: r₀) :
    prior xs n = optPtr l₀.getLast? ∧ afterWord xs n = optPtr r₀.head? := by
  subst xs
  have free : n ∉ l₀ := fun hit => (List.nodup_append.mp nd).2.2 _ hit _ List.mem_cons_self rfl
  have idx : (l₀ ++ n :: r₀).idxOf n = l₀.length := by simp [List.idxOf_append,free]
  have mem : n ∈ l₀ ++ n :: r₀ := by simp
  rw [prior,afterWord,ite_eq_left mem,ite_eq_left mem,idx,prev,next,List.take_left,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  cases r₀ <;> exact ⟨rfl,rfl⟩

theorem chain_adjacent {e : Edge} (edge : e ∈ Hull.chain a b m)
    (pos : xs = l₀ ++ a :: (m ++ b :: r₀)) :
    ∃ left right, xs = left ++ e.1 :: e.2 :: right := by
  induction m generalizing l₀ a with
  | nil =>
    obtain rfl := List.mem_singleton.mp edge
    exact ⟨_,_,pos⟩
  | cons c m ih =>
    rcases List.mem_cons.mp edge with rfl|rest
    · exact ⟨_,_,pos⟩
    exact ih (l₀:=l₀++[a]) rest (by simp [pos])

theorem chain_words {e : Edge} (edge : e ∈ Hull.chain a b m)
    (nd : xs.Nodup) (pos : xs = l₀ ++ a :: (m ++ b :: r₀)) :
    afterWord xs e.1 = .ptr e.2 ∧ prior xs e.2 = .ptr e.1 := by
  obtain ⟨l,r,eq⟩ := chain_adjacent edge pos
  have split : xs = (l ++ [e.1]) ++ e.2 :: r := by simp [eq]
  rw [(words nd eq).2,(words nd split).1,List.getLast?_concat]
  exact ⟨rfl,rfl⟩

def cleared (old : List ℕ) (pivot n : ℕ) :=
  (if n = pivot then Word.nil else prior old n,
   if n = pivot then Word.nil else afterWord old n)

variable {past : List ℕ}
theorem exterior (old : past.Nodup) (nd : xs.Nodup)
    (was : past = l₀ ++ a :: c :: b :: r₀)
    (pos : xs = l₀ ++ a :: (m ++ b :: r₀))
    (off : n ∉ m) :
    (n ≠ b → (cleared past c n).1 = prior xs n) ∧
    (n ≠ a → (cleared past c n).2 = afterWord xs n) := by
  have sep (mem : n ∈ l₀ ++ a :: b :: r₀) : n ≠ c := by
    have split : past = (l₀ ++ [a]) ++ c :: b :: r₀ := by simp [was]
    rw [split,List.nodup_append,List.nodup_cons] at old
    intro eq
    subst n
    rw [show l₀ ++ a :: b :: r₀ = (l₀ ++ [a]) ++ b :: r₀ from by simp] at mem
    exact (List.mem_append.mp mem).elim (fun m => old.2.2 _ m _ List.mem_cons_self rfl) old.2.1.1
  by_cases left : n ∈ l₀
  · have ne := sep (by simp [left])
    obtain ⟨l,r,e⟩ := List.append_of_mem left
    have w : past = l ++ n :: (r ++ a :: c :: b :: r₀) := by simp [was,e]
    have y : xs = l ++ n :: (r ++ a :: (m ++ b :: r₀)) := by simp [pos,e]
    rw [cleared,ite_eq_right ne,ite_eq_right ne,(words old w).1,(words old w).2,
      (words nd y).1,(words nd y).2]
    cases r <;> exact ⟨fun _ => rfl,fun _ => rfl⟩
  by_cases right : n ∈ r₀
  · have ne := sep (by simp [right])
    obtain ⟨l,r,e⟩ := List.append_of_mem right
    have w : past = (l₀ ++ [a,c,b] ++ l) ++ n :: r := by simp [was,e]
    have y : xs = (l₀ ++ a :: m ++ [b] ++ l) ++ n :: r := by simp [pos,e]
    rw [cleared,ite_eq_right ne,ite_eq_right ne,(words old w).1,(words old w).2,
      (words nd y).1,(words nd y).2]
    simp only [show [a,c,b] = [a,c] ++ [b] from rfl,←List.append_assoc,
      List.getLast?_append,List.getLast?_singleton]
    exact ⟨fun _ => rfl,fun _ => trivial⟩
  by_cases first : n = a
  · subst n
    rw [cleared,ite_eq_right (sep (by simp)),(words old was).1,(words nd pos).1]
    simp
  by_cases last : n = b
  · subst n
    have w : past = (l₀ ++ [a,c]) ++ b :: r₀ := by simp [was]
    have y : xs = (l₀ ++ a :: m) ++ b :: r₀ := by simp [pos]
    rw [cleared,ite_eq_right (sep (by simp)),ite_eq_right (sep (by simp)),(words old w).2,(words nd y).2]
    simp
  by_cases gone : n = c
  · subst c; simp [cleared,prior,afterWord,pos,left,right,off,first,last]
  simp [cleared,gone,prior,afterWord,pos,was,left,right,off,first,last]

end IndexedHull
end DCH.Unified.Merger.PhysMergerFinal.Finish
