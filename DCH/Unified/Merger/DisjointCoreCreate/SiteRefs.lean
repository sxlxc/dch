module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteRows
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
open TieBookWrapper (Split leftRead rightRead)
namespace Log

variable {x : Data} {I : Inputs} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {w : Word} {n : Option ℕ} {o : OwnerRec}

structure Files (x : Data) (h : Heap) : Prop where
  stack : ∀ d, ∃ g, Archive.Stack g .nil (x.archive d) ∧ HeapSub g h
  facts : ∀ d, ∀ z ∈ x.archive d, Facts x d h z

theorem equal (a : HeapSub g h) (c : HeapSub f h) (e : g.keys = f.keys) : g = f := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ g.keys
  · obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    rw [e] at m
    obtain ⟨q,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact lk.trans ((a _ _ lk).symm.trans ((c _ _ rd).trans rd.symm))
  rw [Finmap.lookup_eq_none.mpr (mt Finmap.mem_keys.mpr m)]
  rw [e] at m
  exact (Finmap.lookup_eq_none.mpr (mt Finmap.mem_keys.mpr m)).symm

theorem Files.sites (a : Files x h) : Reown.Sites x h := by
  intro d g inc inv
  obtain ⟨k,st,sub⟩ := a.stack d
  rw [equal inc sub (inv.keys.trans st.inv.keys.symm)]
  exact st.own

theorem Files.resident (a : Files x h) (inc : x.hull ⊆ x.all) (d) : Resident x h d := by
  obtain ⟨_,st,sub⟩ := a.stack d
  exact Log.resident st sub (a.facts d) inc

theorem both {b} (m : z ∈ x.archive b) : z ∈ x.both := by
  cases b
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem group (m : z ∈ x.both) : ∃ b, z ∈ x.archive b := by
  rcases List.mem_append.mp m with a|a
  · exact ⟨false,a⟩
  exact ⟨true,a⟩

theorem siteIds (m : z ∈ x.both) : z.ids ⊆ x.bodyIds :=
  fun _ n => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,n⟩)

theorem siteAddr (m : z ∈ x.both) : z.addr ∈ x.bodyIds :=
  siteIds m (by simp [SiteData.ids])

theorem siteAddrs (x : Data) (b : Bool) : (x.archive b).map SiteData.addr ⊆ x.bodyIds := by
  intro i m
  obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
  exact siteAddr (both n)

theorem boundPtr {v : BoundRec} (m : v.stored x h)
    (inside : ∀ l ∈ v.line, l.addr ∈ x.bodyIds) (i) : Ref x (boundRow v .nil i) := by
  intro a ptr
  fin_cases i <;> simp [boundRow] at ptr
  · exact ptr ▸ (refs m.1).2.1
  · obtain ⟨l,n,e⟩ := Option.map_eq_some_iff.mp (opt_eq ptr)
    exact e ▸ inside _ n
  exact ptr ▸ (refs m.1).1

theorem cutRef {c : Cut} (m : c ∈ x.cuts false ++ x.cuts true) {i} (n : i ∈ c.ids) :
    i ∈ x.bodyIds :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,n⟩))

theorem hitRef {v : Loc} (m : x.hitPoint v) : v.cache ∈ x.bodyIds := by
  rcases m with n|⟨c,mc,e⟩
  · exact (refs n).2.1
  exact cutRef mc (by rcases e with rfl|rfl <;> simp [Cut.ids])

theorem linePtr {l : Line} (m : l.a ∈ x.all) (n : l.b ∈ x.all)
    (h : x.hitSource l) (k : ∀ v ∈ l.hitB, x.hitPoint v) (i) :
    Ref x (lineRow l i) := by
  intro a ptr
  fin_cases i <;> simp [lineRow] at ptr
  · exact ptr ▸ (refs m).2.1
  · exact ptr ▸ (refs n).2.1
  · obtain ⟨v,l,rfl⟩ := Option.map_eq_some_iff.mp (opt_eq ptr)
    exact hitRef (h.point _ l)
  · obtain ⟨v,l,rfl⟩ := Option.map_eq_some_iff.mp (opt_eq ptr)
    exact hitRef (k _ l)
  have eq := opt_eq ptr
  rcases h with ⟨e,_⟩|⟨c,mc,e,_⟩
  · rw [e] at eq;contradiction
  obtain rfl := Option.some.inj (e.symm.trans eq)
  exact cutRef mc List.mem_cons_self

end Log
end DCH.Unified.Merger.DisjointCoreCreate
