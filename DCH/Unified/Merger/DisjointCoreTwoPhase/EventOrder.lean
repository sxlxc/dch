module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventDrain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (repeatWhileNeq whileNeq_step whileNeq_done)
namespace Emit
variable {s : Splitter.Mem} {e : Event} {xs ys : List Event}

def key (e : Event) := e.row 2
def label (f : Word → Point) (e : Event) := f (key e)

theorem origin {a : Event} (m : a ∈ collect xs ys) :
    ∃ b ∈ xs ++ ys, key b = key a ∧ b.query = a.query ∧ b.slot = a.slot := by
  induction xs generalizing ys with
  | nil => exact ⟨a,m,rfl,rfl,rfl⟩
  | cons e xs ih =>
    obtain ⟨b,h,k,q⟩ := ih m
    rcases List.mem_append.mp h with hx|hy
    · exact ⟨b,List.mem_append.mpr (.inl (.tail _ hx)),k,q⟩
    have sub : push e ys ⊆ relink e ys :: ys := by
      cases ys with
      | nil => exact List.Subset.refl _
      | cons y ys =>
        unfold push;rw [cons];split
        · exact List.subset_cons_of_subset _ (List.Subset.refl _)
        exact List.Subset.refl _
    rcases List.mem_cons.mp (sub hy) with rfl|h
    · exact ⟨e,List.mem_cons_self,k,q⟩
    exact ⟨b,List.mem_append.mpr (.inr h),k,q⟩

def Coherent (f : Word → Point) (xs : List Event) :=
  ∀ a ∈ xs, ∀ b ∈ xs, (label f a).1 = (label f b).1 → key a = key b

theorem order_collect (f : Word → Point)
    (rev : xs.Pairwise (fun a b => (label f b).1 ≤ (label f a).1))
    (ord : (ys.map (label f)).Pairwise (fun a b => a.1 < b.1))
    (prior : ∀ a ∈ xs, ∀ b ∈ ys, (label f a).1 ≤ (label f b).1)
    (coh : Coherent f (xs ++ ys)) :
    let zs := (collect xs ys).map (label f)
    zs.Pairwise (fun a b => a.1 < b.1) ∧
      zs.toFinset = ((xs ++ ys).map (label f)).toFinset := by
  induction xs generalizing ys with
  | nil => exact ⟨ord,rfl⟩
  | cons e xs ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp rev
    have mem : e ∈ (e::xs) ++ ys := List.mem_cons_self
    have back (b) (h : b ∈ ys) := List.mem_append.mpr (Or.inr h :
      b ∈ e::xs ∨ b ∈ ys)
    have eq : key (relink e ys) = key e := rfl
    have pair := ordered (e:=relink e ys) (label f) ord (prior e List.mem_cons_self)
      (fun b m => ⟨fun h => congrArg (fun k => (f k).1) (show key e = key b from h),
        coh e mem b (back _ m)⟩)
      (fun b m h => congrArg f (coh e mem b (back _ m) h))
    have sub (b) (h : b ∈ push e ys) : b = relink e ys ∨ b ∈ ys := by
      cases ys with
      | nil => simpa [push,cons] using h
      | cons y ys =>
        rw [push,cons] at h
        split at h
        · exact .inr h
        exact List.mem_cons.mp h
    have lift (b) (m : b ∈ xs ++ push e ys) :
        ∃ d ∈ (e::xs) ++ ys, key d = key b := by
      rcases List.mem_append.mp m with x|y
      · exact ⟨b,List.mem_append.mpr (.inl (.tail _ x)),rfl⟩
      rcases sub b y with rfl|z
      · exact ⟨e,mem,eq.symm⟩
      exact ⟨b,back b z,rfl⟩
    have next : Coherent f (xs ++ push e ys) := by
      intro a ha b hb
      obtain ⟨c,u,v⟩ := lift a ha
      obtain ⟨d,i,j⟩ := lift b hb
      unfold label
      rw [← v,← j]
      exact coh c u d i
    obtain ⟨o,set⟩ := ih tail pair.1 (fun a m b h => by
      rcases sub b h with rfl|z
      · exact front a m
      exact prior a (.tail _ m) b z) next
    refine ⟨o,set.trans ?_⟩
    have same : ((cons (relink e ys) ys).map (label f)).toFinset =
        insert (label f e) (ys.map (label f)).toFinset := pair.2.2
    simp only [List.map_append,List.toFinset_append,same,List.map_cons,List.toFinset_cons]
    ext x
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
