module
public import DCH.Unified.Merger.SpineCore.ThreadPlan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

def joinAt (h : Heap) (p : Option ℕ) (i : ℕ) :=
  updField (updField h p 8 (.ptr i)) (some i) 7 (optPtr p)

def stitch (h : Heap) (p : Option ℕ) : List SiteData → Heap
  | [] => updField h p 8 .nil
  | z::zs => stitch (joinAt h p z.addr) (some z.addr) zs

variable {h : Heap} {p : Option ℕ} {i : ℕ} {row : Row} {zs : List SiteData}

@[simp] theorem join_keys (h : Heap) (p : Option ℕ) (i : ℕ) :
    (joinAt h p i).keys = h.keys := by simp [joinAt]

@[simp] theorem stitch_keys (h : Heap) (p : Option ℕ) (zs : List SiteData) :
    (stitch h p zs).keys = h.keys := by
  induction zs generalizing h p <;> simp_all [stitch]

theorem stitch_off (off : i ∉ zs.map SiteData.addr) (ne : p ≠ some i) :
    (stitch h p zs).lookup i = h.lookup i := by
  induction zs generalizing h p with
  | nil => exact updField_lookup_ne _ _ ne
  | cons z zs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    have diff : some z.addr ≠ some i := mt Option.some.inj (Ne.symm off.1)
    rw [stitch,ih off.2 diff,joinAt,updField_lookup_ne _ _ diff,updField_lookup_ne _ _ ne]

theorem stitch_first (off : i ∉ zs.map SiteData.addr) (lk : h.lookup i = some row) :
    (stitch h (some i) zs).lookup i = some (Function.update row 8 (ptr zs)) := by
  cases zs with
  | nil => exact updField_lookup_self _ _ lk
  | cons z zs =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    have diff : some z.addr ≠ some i := mt Option.some.inj (Ne.symm off.1)
    rw [stitch,stitch_off off.2 diff,joinAt,updField_lookup_ne _ _ diff]
    exact updField_lookup_self _ _ lk

theorem stitch_links (p : Option ℕ) (nd : (zs.map SiteData.addr).Nodup)
    (mem : ∀ z ∈ zs, z.addr ∈ h.keys) :
    ∀ l z r, zs = l ++ z::r → ∃ q, (stitch h p zs).lookup z.addr = some q ∧
      q 7 = optPtr ((l.getLast?.map SiteData.addr).or p) ∧ q 8 = ptr r := by
  induction zs generalizing h p with
  | nil => simp
  | cons v zs ih =>
    obtain ⟨off,rest⟩ := List.nodup_cons.mp nd
    rintro (_|⟨u,l⟩) z r eq
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      have m : v.addr ∈ (updField h p 8 (.ptr v.addr)).keys := by
        rw [updField_keys];exact mem v List.mem_cons_self
      obtain ⟨q,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
      rw [stitch]
      exact ⟨_,stitch_first off (updField_lookup_self 7 (optPtr p) lk),rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    rw [stitch]
    have tail := ih (h:=joinAt h p v.addr) (some v.addr) rest
      (fun w n => by rw [join_keys];exact mem w (.tail _ n)) l z r rfl
    cases l with
    | nil => exact tail
    | cons w l =>
      have opt : ((w::l).getLast?.map SiteData.addr).or (some v.addr) =
          ((v::w::l).getLast?.map SiteData.addr).or p := by
        simp [List.getLast?_eq_some_getLast]
      rw [←opt]
      exact tail

theorem linked {x : Data} (nd : ((spine x).map SiteData.addr).Nodup)
    (mem : ∀ z ∈ spine x, z.addr ∈ h.keys) : SitesLinked x (stitch h none (spine x)) := by
  intro l z r eq
  simpa [ptr,front] using stitch_links none nd mem l z r eq

end DCH.Unified.Merger.SpineCore.Init
