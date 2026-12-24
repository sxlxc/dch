module
public import DCH.Unified.Merger.DisjointCoreCreate.FindVisit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate
open TieBookWrapper (Split rightRead)
namespace Log

def Linked (x : Data) (z : SiteData) (h k : Heap) (ss : List SiteData) :=
  ∃ o u v, Bridge.OwnerAt x z o ∧ Bridge.Added h k (firstId ss) z o u v

def Entry (I : Inputs) (x : Data) (d : Bool) (z : SiteData) (k : Heap) :=
  ∃ f ss, SiteHead f (optPtr (firstId ss)) ∧ z.polarity = d ∧
    (Linked x z f k ss ∨ ∃ g r, Cell.Added I x d g f k ss z r)

def Items (I : Inputs) (x : Data) (d : Bool) (h : Heap) (ss : List SiteData) :=
  ∀ z ∈ ss, ∃ k, Entry I x d z k ∧ ∀ i ∈ z.ids.tail, h.lookup i = k.lookup i

variable {x : Data} {I : Inputs} {d : Bool} {f h g k : Heap} {ss : List SiteData}
  {w : Word} {z : SiteData} {n : Option ℕ}

theorem tail (z : SiteData) : z.ids = z.addr :: z.ids.tail := by simp [SiteData.ids]

theorem member {v : SiteData} {i : ℕ} (m : v ∈ ss) (n : i ∈ v.ids.tail) :
    i ∈ ss.flatMap SiteData.ids := by
  refine List.mem_flatMap.mpr ⟨_,m,?_⟩
  rw [tail v];exact .tail _ n

theorem Items.change (a : Items I x d h ss) (e : ∀ i ∈ ss.flatMap SiteData.ids,
    g.lookup i = h.lookup i) : Items I x d g ss := by
  intro v m
  obtain ⟨_,b,p⟩ := a v m
  exact ⟨_,b,fun i n => (e i (member m n)).trans (p i n)⟩

theorem avoids {v : SiteData} {i : ℕ} (nd : (ss.flatMap SiteData.ids).Nodup)
    (m : v ∈ ss) (n : i ∈ v.ids.tail) : firstId ss ≠ some i := by
  cases ss with
  | nil => contradiction
  | cons s ss =>
    change some s.addr ≠ some i
    rintro e
    obtain rfl := Option.some.inj e
    rw [List.flatMap_cons,tail s,List.cons_append,List.nodup_cons] at nd
    rcases List.mem_cons.mp m with rfl|m
    · exact nd.1 (List.mem_append_left _ n)
    exact nd.1 (List.mem_append_right _ (member m n))

theorem add (a : Items I x d h ss) (chain : ChainAt f h w ss)
    (push : Push h k (firstId ss) z) (entry : Entry I x d z k) :
    Items I x d k (z::ss) := by
  intro v m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,entry,fun _ _ => rfl⟩
  obtain ⟨g,part,stack⟩ := chain.parts
  obtain ⟨y,b,e⟩ := a v m
  obtain ⟨_,_,fr,sp⟩ := push.parts
  refine ⟨y,b,?_⟩
  intro i n
  have mem : i ∈ g := by
    rw [← Finmap.mem_keys,stack.inv.keys];exact List.mem_toFinset.mpr (member m n)
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp mem
  have rd := part.read lk
  have ne : i ≠ z.addr := fun eq => fr (eq ▸ Finmap.mem_of_lookup_eq_some rd)
  have end_ := avoids stack.inv.simple m n
  rw [← e i n,rd,sp.eq]
  apply rightRead sp.sep
  rw [Finmap.lookup_insert_of_ne _ ne,updField_lookup_ne _ _ end_,rd]

end Log
end DCH.Unified.Merger.DisjointCoreCreate
