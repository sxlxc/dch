module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateJobs
public import DCH.Unified.Merger.TwoPhaseEngine.Region
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreTwoPhase CertRefine
open TieBookWrapper (Heap Split)
open scoped Classical

def descriptors (z : SiteData) :=
  [z.lo.addr,z.hi.addr] ++ (z.lo.line.map Line.addr).toList ++
    (z.hi.line.map Line.addr).toList ++ (z.owner.map OwnerRec.addr).toList

theorem site_parts (z : SiteData) : z.ids = z.addr :: (descriptors z ++ z.storage.keys.toList) := rfl

namespace Region
variable {h g f : Heap} {xs ys : List ℕ}

theorem insert (a : Region h f xs) {i : ℕ} (off : i ∉ h) (r : TieBookWrapper.Row) :
    Region (h.insert i r) f (i::xs) := by
  obtain ⟨m,n⟩ := not_or.mp (mt (a.domain _).mpr off)
  refine ⟨List.nodup_cons.mpr ⟨m,a.unique⟩,?_,?_,fun _ _ lk => Divide.include_insert off r _ _ (a.keep _ _ lk)⟩
  · intro j mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact n
    exact a.free _ mem
  intro j
  rw [Finmap.mem_insert,a.domain,List.mem_cons,or_assoc]

theorem move (a : Region h f (xs ++ ys)) : Region h f (ys ++ xs) :=
  a.perm List.perm_append_comm

theorem swap {zs : List ℕ} (a : Region h f (xs ++ (ys ++ zs))) :
    Region h f (ys ++ (xs ++ zs)) := by
  rw [←List.append_assoc] at a ⊢
  exact a.perm (List.perm_append_comm.append_right _)

theorem build {b : Bool} {w : Word} {zs : List SiteData}
    (stack : Fusion.Pushed b g w h zs)
    (a : Region g f (zs.reverse.flatMap descriptors ++ xs)) :
    Region h f (zs.reverse.flatMap SiteData.ids ++ xs) := by
  induction stack generalizing xs with
  | nil => exact a
  | @cons g h w z zs sep fresh _ _ _ _ _ _ ih =>
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc] at a ⊢
    apply ih
    have more := a.push (show Split (z.storage ∪ g) z.storage g from ⟨rfl,sep⟩)
    have cells := more.swap
    have step := cells.insert fresh (siteRow z .nil .nil (Fusion.bracketL z.lo) (Fusion.bracketR z.hi) w)
    rw [site_parts,List.cons_append,List.append_assoc]
    have perm := (List.perm_middle (a:=z.addr) (l₁:=zs.reverse.flatMap descriptors)
      (l₂:=z.storage.keys.toList ++ (descriptors z ++ xs)))
    exact (step.perm perm.symm).perm (List.Perm.append_left _ (.cons _ (by
      rw [←List.append_assoc,←List.append_assoc]
      exact List.perm_append_comm.append_right _)))

end Region

namespace Second
open Fusion PerturbCmp
variable {S T : Finset Point} {K : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S K tab)} {ys zs : List SiteData} {τ : Params} {b : Bool}
  {v : State} {base f : Heap}

theorem Built.layout (built : Built b τ base zs blocks v ys)
    (bounds : ∀ g, Retained base .nil g (saved v (cell 31)) zs.reverse →
      Pushed (!b) g .nil v.heap ys → Region g f (ys.reverse.flatMap descriptors)) :
    Refine.Layout f v (jobs blocks ys) [] := by
  obtain ⟨g,kept,stack⟩ := built.retained
  have a := bounds g kept stack
  have live : Region v.heap f (ys.reverse.flatMap SiteData.ids) := by
    simpa using Region.build (xs:=[]) stack (by simpa using a)
  simp only [Refine.Layout,Refine.footprint,(jobs_sites built.models).1,List.append_nil]
  exact ⟨live.split,live.unique,by simp,built.worklist,built.head,built.zero,built.clear,by
    simp [Refine.StackRows]⟩

end Second
end DCH.Unified.Merger.TwoPhaseEngine
