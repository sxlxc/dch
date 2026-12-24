module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineBack.Geometry
import Mathlib.Tactic

/-! An owner incident to a touched site gets both links from that site and its neighbor. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
open Cross Axis Overlay Historical Seeding DisjointCoreFront
open FingerTree24Mut (Step)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Touch
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {z : SiteData} {o : OwnerRec} {p q : List SiteData} {high : Bool}
  {dst left right : Option ℕ} {s : Mem}

def previous (high : Bool) (p : List SiteData) (z : SiteData) :=
  if high then some z.addr else p.getLast?.map SiteData.addr

def next_ (high : Bool) (z : SiteData) (q : List SiteData) :=
  if high then q.head?.map SiteData.addr else some z.addr

theorem split_at {a b : ℝ} (t : Tiles c a b (p ++ z :: q)) :
    Tiles c a (c.lo z) p ∧ Tiles c (c.lo z) b (z::q) ∧
    Tiles c a (c.hi z) (p++[z]) ∧ Tiles c (c.hi z) b q := by
  induction p generalizing a with
  | nil =>
    cases t with
    | cons lo lt rest =>
      cases lo
      exact ⟨.nil,.cons rfl lt rest,.cons rfl lt .nil,rest⟩
  | cons u us ih =>
    cases t with
    | cons lo lt rest =>
      obtain ⟨before,after,e,f⟩ := ih rest
      exact ⟨.cons lo lt before,after,.cons lo lt e,f⟩

theorem fields (live : LiveGraph x r base g tab) (logic : BareLogical x I G u)
    (m : Model τ A I x c) (seq : spine x = p ++ z :: q)
    (mo : o ∈ owners x) (hit : target tab high z = some o.addr) :
    pick tab true o.addr .nil (spine x) = optPtr (previous high p z) ∧
    pick tab false o.addr .nil (spine x) = optPtr (next_ high z q) := by
  obtain ⟨w,desc⟩ := m.describe mo
  have l (y) (my : y ∈ spine x) : target tab true y = some o.addr ↔ c.hi y = w.e.point.1 :=
    (slot_iff live logic my mo true).trans (left_match live m my mo desc)
  have e (y) (my : y ∈ spine x) : target tab false y = some o.addr ↔ c.lo y = w.e.point.1 :=
    (slot_iff live logic my mo false).trans (right_match live m my mo desc)
  have tiles := m.tiles (m.strip false).some
  rw [seq] at tiles
  obtain ⟨a,b,c',d⟩ := split_at tiles
  have mz : z ∈ spine x := by simp [seq]
  cases high
  · have eq := (e z mz).mp hit
    rw [eq] at a b
    rw [seq]
    exact picks a b (fun _ mem => l _ (seq.symm ▸ mem)) (fun _ mem => e _ (seq.symm ▸ mem))
  have eq := (l z mz).mp hit
  rw [eq] at c' d
  have seq' : spine x = (p++[z]) ++ q := by simpa using seq
  rw [seq']
  simpa [previous,next_] using picks (tab:=tab) (i:=o.addr) c' d
    (fun _ mem => l _ (seq'.symm ▸ mem)) (fun _ mem => e _ (seq'.symm ▸ mem))


end Touch
end DCH.Unified.Merger.SpineBack
