module
public import DCH.Unified.Merger.DisjointCoreFront.Locate
public import DCH.Unified.Merger.DisjointCoreFront.Exposed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.Guard
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open InitLane (Wide)
open scoped Classical

def cursor (x : Data) (w : Word) := w = .nil ∨ ∃ z ∈ x.both, w = .ptr z.addr

def contact (v : Loc) (d : Bool) (z : SiteData) :=
  ∃ o ∈ z.owner, (o.dst d).node = v.node

def found (x : Data) (v : Loc) (d : Bool) (w : Word) :=
  ∃ z ∈ x.both, w = .ptr z.addr ∧ contact v d z

def reachable (x : Data) (v : Loc) (d back : Bool) (w : Word) (k : ℕ) :=
  ∃ z ∈ x.both, contact v d z ∧ SiteReach x.archive back z w k

def link (back : Bool) : Fin 10 := if back then 0 else 1
def endpoint (d : Bool) : Fin 10 := if d then 1 else 0

variable {x : Data} {r k : ℕ} {h : Heap} {v : Loc} {d back : Bool}
  {z : SiteData} {w : Word}

theorem initial (idx : IndexedAt x v w) : cursor x w := by
  rcases idx with ⟨e,_⟩|⟨s,m,e,_⟩
  · exact .inl e
  exact .inr ⟨_,m,e⟩

theorem follow (x : Data) (b back : Bool) (i : ℕ) :
    cursor x (siteHop back ((x.archive b).map SiteData.addr) i) := by
  let ids := (x.archive b).map SiteData.addr
  suffices ∀ a : Option ℕ, (∀ j ∈ a, j ∈ ids) → cursor x (optPtr a) by
    rw [siteHop]
    split
    · exact this _ fun _ e => List.mem_of_mem_take (List.mem_of_getLast? e)
    exact this _ fun _ e => List.mem_of_getElem? e
  rintro (_|j) sub
  · exact .inl rfl
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp (sub j rfl)
  exact .inr ⟨s,both_mem m,rfl⟩

theorem advance (g : Graph x r h) {p q : Word} (m : z ∈ x.both)
    (lk : h.lookup z.addr = some (siteRow z p q)) (back : Bool) :
    cursor x ((siteRow z p q) (link back)) ∧
      (reachable x v d back (.ptr z.addr) (k+1) →
       found x v d (.ptr z.addr) ∨ reachable x v d back ((siteRow z p q) (link back)) k) := by
  constructor
  · have pos : ∃ b, z ∈ x.archive b := by
      rcases List.mem_append.mp m with a|a
      · exact ⟨false,a⟩
      exact ⟨true,a⟩
    obtain ⟨b,n⟩ := pos
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp n
    have eq := Option.some.inj (lk.symm.trans ((g.resident b).rows i hi).1)
    rw [eq]
    cases back
    · exact follow x b false i
    exact follow x b true i
  rintro ⟨a,n,hit,path⟩
  generalize eq : Word.ptr z.addr = u at path
  cases path with
  | here => exact .inl ⟨_,n,rfl,hit⟩
  | step b i hi tail =>
    rw [Word.ptr.inj eq] at lk
    have same := Option.some.inj (lk.symm.trans ((g.resident b).rows i hi).1)
    refine .inr ⟨_,n,hit,?_⟩
    rw [same]
    cases back <;> exact tail

theorem match_iff (g : Graph x r h) (m : z ∈ x.both) :
    found x v d (.ptr z.addr) ↔ contact v d z := by
  refine ⟨?_,fun hit => ⟨_,m,rfl,hit⟩⟩
  rintro ⟨a,n,eq,hit⟩
  have nd := (List.nodup_append.mp (List.nodup_cons.mp g.unique).2).2.1
  have simple : (x.both.map SiteData.addr).Nodup := by
    apply List.Sublist.nodup _ nd
    clear n m eq hit
    generalize x.both = xs
    induction xs with
    | nil => exact .slnil
    | cons s ss ih =>
      rw [List.map_cons,List.flatMap_cons]
      exact (List.Sublist.append (show List.Sublist [s.addr] s.ids by
        exact List.singleton_sublist.mpr (by simp [SiteData.ids])) ih)
  exact (List.inj_on_of_nodup_map simple n m (Word.ptr.inj eq.symm)) ▸ hit

end DCH.Unified.Merger.DisjointCoreFront.Guard
