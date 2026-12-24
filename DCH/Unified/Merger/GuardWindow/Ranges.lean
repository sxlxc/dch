module

public import DCH.Unified.Merger.GuardWindow.PhaseOne
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


namespace Cut
open SymbolicApply DirectLinks
variable {h : Rows 10} {xs : Entries} {bs : List Boundary} {z : Word}

def chunks (xs : Entries) : List Boundary → List Entries
  | [] => []
  | b::bs => xs.takeWhile (before b.x) :: chunks (rest b.x xs) bs

theorem cover (xs : Entries) (bs : List Boundary) :
    (chunks xs bs).flatten ++ remaining xs bs = xs ∧ (chunks xs bs).length = bs.length := by
  induction bs generalizing xs with
  | nil => simp [chunks,remaining]
  | cons b bs ih =>
    obtain ⟨a,c⟩ := ih (rest b.x xs)
    simp only [chunks,remaining,List.flatten_cons,List.append_assoc,a,c,List.length_cons]
    exact ⟨List.takeWhile_append_dropWhile ..,trivial⟩

theorem complete {last : Boundary} (ends : bs.getLast? = some last)
    (bound : ∀ x ∈ xs, x.2.pt.1 < last.x) : (chunks xs bs).flatten = xs := by
  suffices remaining xs bs = [] by simpa only [this,List.append_nil] using (cover xs bs).1
  induction bs generalizing xs with
  | nil => contradiction
  | cons b bs ih =>
    rw [remaining]
    cases bs with
    | nil =>
      have eq : b = last := Option.some.inj ends
      subst b
      rw [remaining]
      clear ih
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        have lt := bound _ List.mem_cons_self
        simpa only [rest,List.dropWhile_cons,before,decide_eq_true lt,↓reduceIte] using
          ih (fun _ m => bound _ (.tail _ m))
    | cons c cs =>
      apply ih ends
      exact fun _ m => bound _ (List.dropWhile_subset _ m)

theorem unchanged (path : Path h z bs) (nd : (bs.map Boundary.addr).Nodup)
    (xs : Entries) (i : ℕ) (k : Fin 10) (a : k ≠ 6) (b : k ≠ 7) :
    fieldAt (populate h xs bs) i k = fieldAt h i k := by
  induction bs generalizing xs h with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rw [populate,ih (path.2.2.2.2.change ne _) tail]
    by_cases eq : i = c.addr
    · subst i
      rw [at_read (Finmap.lookup_insert _),at_read path.1,preserved _ _ _ a b]
    simp [fieldAt,Finmap.lookup_insert_of_ne _ eq]

theorem index (path : Path h z bs) (nd : (bs.map Boundary.addr).Nodup)
    (xs : Entries) {hs : List Header} {ms : List (ℕ × Bool × ℕ)} (rep : SiteIndexRep h hs ms) :
    SiteIndexRep (populate h xs bs) hs ms := by
  have move (i : ℕ) (m : i ∈ h) : i ∈ populate h xs bs :=
    Finmap.mem_keys.mp ((populated path nd).2.symm ▸ Finmap.mem_keys.mpr m)
  have eq := unchanged path nd xs
  refine ⟨⟨fun e m => move _ (rep.live e m),?_,?_⟩,rep.unique,?_⟩
  · intro e m
    rw [eq _ 0 (by decide) (by decide),eq _ 1 (by decide) (by decide),
      eq _ 2 (by decide) (by decide),eq _ 3 (by decide) (by decide),eq _ 4 (by decide) (by decide)]
    exact rep.fields _ m
  · intro m hm
    obtain ⟨v,u,f⟩ := rep.direct m hm
    exact ⟨move _ v,u,(eq _ _ (by unfold marker;split <;> decide)
      (by unfold marker;split <;> decide)).trans f⟩
  suffices ∀ w is, DLL h sitePrev siteNext w is →
      DLL (populate h xs bs) sitePrev siteNext w is from this _ _ rep.thread
  intro w is
  induction is generalizing w with
  | nil => exact id
  | cons i is ih =>
    intro link
    exact ⟨(eq _ _ (by decide) (by decide)).trans link.1,
      (eq _ _ (by decide) (by decide)).trans link.2.1,ih _ link.2.2⟩

theorem applied {e : Update.Edit} {initial : Rows 10} {t : Params} (geom : Update.Applied e initial h t)
    (path : Path h z bs) (nd : (bs.map Boundary.addr).Nodup)
    (dis : List.Disjoint (bs.map Boundary.addr) (e.patch.map Prod.fst)) :
    Update.Applied e initial (populate h e.patch bs) t := by
  intro S T U H c L addr rep valid shr inj patch l m r
  have dec : decodeMarkedPatch t (decodeShortcutWord H addr) (populate h e.patch bs) e.patch =
      decodeMarkedPatch t (decodeShortcutWord H addr) h e.patch := by
    apply List.map_congr_left
    intro x mem
    rw [populate_outside (fun a => dis a (List.mem_map_of_mem mem))]
  dsimp only
  rw [(populated (xs:=e.patch) path nd).2,dec]
  exact geom S T U H c L addr rep valid shr inj patch l m r

end Cut

end DCH.Unified.Merger.GuardWindow
