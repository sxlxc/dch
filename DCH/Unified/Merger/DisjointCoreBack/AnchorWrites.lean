module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.Anchor
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate Archive
open Incident (Ready Tour Read Writes)
open TieBookWrapper (Mem Heap Row Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {s t : Mem} {ws : List (ℕ × ℕ)} {p q v : Loc}
  {vs xs ys : List Loc} {i a : ℕ} {w u : Word}

def stamp (h : Heap) (i a : ℕ) := updField h (some i) 7 (.ptr a)
def applyAll (h : Heap) : Writes → Heap
  | [] => h
  | (i,a)::ws => applyAll (stamp h i a) ws

def list (a : ℕ) (vs : List Loc) : Writes := vs.map fun v => (v.cache,a)
def touch (z : SiteData) := list z.addr (z.lo.vertex :: z.hi.vertex :: z.inner.dropLast)
def fullBatch (ss : List SiteData) := ss.flatMap touch

/-- Active spines use the owner and hit table, so the archived interiors
are independent of the address of their current splitter header. -/
def batch (_ : List SiteData) : Writes := []

def Same (h g : Heap) := ∀ i r, h.lookup i = some r →
  ∃ q, g.lookup i = some q ∧ ∀ j : Fin 10, j ≠ 7 → q j = r j

theorem Same.refl (h) : Same h h := fun _ _ lk => ⟨_,lk,fun _ _ => rfl⟩
theorem Same.trans (l : Same h f) (r : Same f g) : Same h g := by
  intro i v e
  obtain ⟨_,lk,p⟩ := l _ _ e
  obtain ⟨_,rd,q⟩ := r _ _ lk
  exact ⟨_,rd,fun j n => (q j n).trans (p j n)⟩

theorem same (h : Heap) (i a : ℕ) : Same h (stamp h i a) := by
  intro k r lk
  by_cases e : k = i
  · subst k
    exact ⟨_,updField_lookup_self _ _ lk,fun _ ne => Function.update_of_ne ne ..⟩
  exact ⟨_,(updField_lookup_ne _ _ (by simpa using Ne.symm e)).trans lk,fun _ _ => rfl⟩

theorem preserve (h : Heap) (ws : Writes) : Same h (applyAll h ws) := by
  induction ws generalizing h with
  | nil => exact Same.refl h
  | cons w ws ih => exact (same _ _ _).trans (ih _)

theorem append (h : Heap) (l r : Writes) :
    applyAll h (l++r) = applyAll (applyAll h l) r := by
  induction l generalizing h with
  | nil => rfl
  | cons w l ih => exact ih _

theorem keys (h : Heap) (ws : Writes) : (applyAll h ws).keys = h.keys := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih => exact (ih _).trans (updField_keys ..)

theorem away (fr : ∀ a, (i,a) ∉ ws) : (applyAll h ws).lookup i = h.lookup i := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨j,a⟩ := w
    have ne : j ≠ i := by rintro rfl;exact fr a List.mem_cons_self
    exact (ih (h:=stamp h j a) (fun a m => fr a (.tail _ m))).trans
      (updField_lookup_ne _ _ (by simpa using ne))



theorem read {j} (l : Read h i j w) (e : Same h g) (ne : j ≠ 7) : Read g i j w := by
  obtain ⟨r,lk,p⟩ := l
  obtain ⟨_,rd,q⟩ := e _ _ lk
  exact ⟨_,rd,(q j ne).trans p⟩

theorem tour (t : Tour h a w vs) (e : Same h g) : Tour g a w vs := by
  induction t with
  | done => exact .done
  | step rd ne _ ih => exact .step (read rd e (by decide)) ne ih

def Linked (h : Heap) (v : Loc) :=
  Read h v.addr 2 (.ptr v.cache) ∧ v.cache ∈ h

theorem Linked.move (l : Linked h v) (e : Same h g) : Linked g v := by
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp l.2
  obtain ⟨_,rd,_⟩ := e _ _ lk
  exact ⟨read l.1 e (by decide),Finmap.mem_of_lookup_eq_some rd⟩

def Path (h : Heap) : List SiteData → Prop
  | [] => True
  | z::ss => (Ready h z (top ss) ∧
      ∀ v ∈ z.lo.vertex :: z.hi.vertex :: z.inner.dropLast, Linked h v) ∧ Path h ss

theorem Path.move (a : Path h ss) (e : Same h g) : Path g ss := by
  induction ss with
  | nil => trivial
  | cons z ss ih =>
    obtain ⟨⟨r,links⟩,tail⟩ := a
    obtain ⟨_,rd,go⟩ := r.route
    refine ⟨⟨⟨read r.next e (by decide),read r.lo e (by decide),read r.hi e (by decide),
      read r.owner e (by decide),read r.left e (by decide),read r.right e (by decide),?_,
      _,read rd e (by decide),tour go e⟩,fun v n => (links v n).move e⟩,ih tail⟩
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp r.live)
    obtain ⟨_,get,_⟩ := e _ _ lk
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some get)

end DCH.Unified.Merger.DisjointCoreBack.Anchor
