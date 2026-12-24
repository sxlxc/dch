module

public import DCH.IntervalTree.Directory
import Mathlib.Tactic

/-! A routing-page search saves only the sibling pointer at each cut.
Replacing an ordinary child copies the search path. When the child splits
the two replacements are spliced at that same cursor and the page is
enumerated in linear work for redistribution. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Directory
open Cslib.Algorithms.Lean
variable {α : Type*}

inductive Frame (α : Type*)
  | left (sibling : Directory α)
  | right (sibling : Directory α)

def Frame.sibling : Frame α → Directory α
  | .left s | .right s => s

def Frame.enclose : Frame α → Directory α → Directory α
  | .left r, l | .right l, r => link l r

def Frame.surround : Frame α → List (Child α) → List (Child α)
  | .left r,xs => xs ++ r.page.entries
  | .right l,xs => l.page.entries ++ xs

def surrounding : List (Frame α) → List (Child α) → List (Child α)
  | [],xs => xs
  | f::fs,xs => surrounding fs (f.surround xs)

private theorem contained (path : List (Frame α)) (xs : List (Child α)) :
    xs.Sublist (surrounding path xs) := by
  induction path generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons f fs ih =>
    apply List.Sublist.trans _ (ih (f.surround xs))
    cases f with
    | left => exact List.sublist_append_left ..
    | right => exact List.sublist_append_right ..

def rebuiltHeight : List (Frame α) → ℕ → ℕ
  | [],d => d
  | f::fs,d => rebuiltHeight fs (1+max d f.sibling.page.height)

structure Focus (α : Type*) where
  entry : Child α
  path : List (Frame α)

def seek (x : ℝ) : Directory α → List (Frame α) → TimeM ℕ (Focus α)
  | .tip e,fs => ⟨⟨e,fs⟩,1⟩
  | .fork _ _ k l r,fs =>
    let n := if x < k then seek x l (.left r::fs) else seek x r (.right l::fs)
    ⟨n.ret,n.time+2⟩

theorem seek_spec (x : ℝ) (p : Directory α) (path : List (Frame α)) :
    let z := seek x p path
    z.ret.entry = (p.page.lookup x).ret ∧
    surrounding z.ret.path [z.ret.entry] = surrounding path p.page.entries ∧
    rebuiltHeight z.ret.path 0 = rebuiltHeight path p.page.height ∧
    z.ret.path.length ≤ path.length+p.page.height ∧ z.time ≤ 2*p.page.height+1 := by
  induction p generalizing path with
  | tip => exact ⟨rfl,rfl,rfl,le_rfl,le_rfl⟩
  | fork lo hi k l r il ir =>
    by_cases left : x < k
    · obtain ⟨hit,eq,height,length,cost⟩ := il (.left r::path)
      simp only [seek,left,ite_true,page,Page.lookup,Page.height]
      refine ⟨hit,eq,height,?_,?_⟩
      · simp only [List.length_cons] at length; omega
      · omega
    · obtain ⟨hit,eq,height,length,cost⟩ := ir (.right l::path)
      simp only [seek,left,ite_false,page,Page.lookup,Page.height]
      change rebuiltHeight _ _ = rebuiltHeight path (1+max r.page.height l.page.height) at height
      rw [max_comm] at height
      refine ⟨hit,eq,height,?_,?_⟩
      · simp only [List.length_cons] at length; omega
      · omega

def safe (fs : List (Frame α)) := ∀ f ∈ fs, f.sibling.WellFormed

theorem seek_safe (x : ℝ) (p : Directory α) (ok : p.WellFormed) (fs : List (Frame α)) (hs : safe fs) :
    safe (seek x p fs).ret.path := by
  induction p generalizing fs with
  | tip => exact hs
  | fork lo hi k l r il ir =>
    by_cases left : x < k
    · simp only [seek,left,ite_true]
      apply il ok.2.1
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact ok.2.2
      · exact hs f hf
    · simp only [seek,left,ite_false]
      apply ir ok.2.2
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact ok.2.1
      · exact hs f hf

def close : List (Frame α) → Directory α → TimeM ℕ (Directory α)
  | [],p => ⟨p,1⟩
  | f::fs,p =>
    let out := close fs (f.enclose p)
    ⟨out.ret,out.time+5⟩

theorem close_spec (fs : List (Frame α)) (p : Directory α) :
    let out := close fs p
    out.ret.page.entries = surrounding fs p.page.entries ∧
    out.ret.page.height = rebuiltHeight fs p.page.height ∧ out.time = 5*fs.length+1 := by
  induction fs generalizing p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨entries,height,cost⟩ := ih (f.enclose p)
    cases f <;> simp_all [close,surrounding,rebuiltHeight,Frame.enclose,Frame.surround,
      Frame.sibling,link,page,Page.entries,Page.height,max_comm,Nat.mul_add]

theorem close_wf (fs : List (Frame α)) (p : Directory α) (hp : p.WellFormed) (hf : safe fs)
    (ord : (surrounding fs p.page.entries).Pairwise (fun a b => a.hi < b.lo))
    (width : ∀ a ∈ surrounding fs p.page.entries, a.lo ≤ a.hi) : (close fs p).ret.WellFormed := by
  induction fs generalizing p with
  | nil => exact hp
  | cons f fs ih =>
    have hs := hf f (by simp)
    have hsub := contained fs (f.surround p.page.entries)
    have o := ord.sublist hsub
    have w := fun a ha => width a (hsub.mem ha)
    apply ih (f.enclose p)
    · cases f <;> apply wf_link <;> assumption
    · exact fun f hmem => hf f (by simp [hmem])
    · cases f <;> exact ord
    · cases f <;> exact width

/-- Difference-list traversal of a full directory. The surrounding
accumulator is shared, so no internal list concatenation is executed. -/
def collect : Directory α → List (Child α) → TimeM ℕ (List (Child α))
  | .tip e,xs => ⟨e::xs,1⟩
  | .fork _ _ _ l r,xs =>
    let back := collect r xs
    let front := collect l back.ret
    ⟨front.ret,front.time+back.time+1⟩

theorem collect_spec (p : Directory α) (tail : List (Child α)) :
    (collect p tail).ret = p.page.entries ++ tail ∧
    (collect p tail).time + 1 = 2*p.page.entries.length := by
  induction p generalizing tail with
  | tip => exact ⟨rfl,rfl⟩
  | fork lo hi cut l r il ir =>
    obtain ⟨ls,lc⟩ := il (collect r tail).ret
    obtain ⟨rs,rc⟩ := ir tail
    constructor
    · change (collect l (collect r tail).ret).ret = (l.page.entries ++ r.page.entries) ++ tail
      rw [ls,rs,List.append_assoc]
    · change (collect l (collect r tail).ret).time+(collect r tail).time+1+1 =
          2*(l.page.entries ++ r.page.entries).length
      rw [List.length_append,Nat.mul_add]
      omega

end DCH.IntervalTree.BTree.Directory
