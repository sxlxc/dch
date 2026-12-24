module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteAttach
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

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Name volume Split)
open Bridge SymbolicCreate
namespace Log

variable {x : Data} {I J : Inputs} {d : Directory} {f h g : Heap} {s t y : Bank}
  {L : Lists} {u : Name} {p q : Loc} {τ : Params}

theorem header (x : Data) (L : Lists) (i : Fin 10) (a : i ≠ 4) (b : i ≠ 5) :
    headerRow (attach x L) i = headerRow x i := by
  fin_cases i <;> first | contradiction | simp [DisjointCore.headerRow,attach]

theorem heads (m : MarkedState d I f s x u h) (a : Tables I x s.heap t L) (low : Ports s t) :
    Heads (small t) (attach x L) := by
  intro i
  by_cases e : i = 4
  · subst i
    obtain ⟨_,_,_,_,side,_⟩ := a false
    exact side.head
  by_cases q : i = 5
  · subst i
    obtain ⟨_,_,_,_,side,_⟩ := a true
    exact side.head
  have p : i.val ≠ 4 := fun z => e (Fin.ext z)
  have v : i.val ≠ 5 := fun z => q (Fin.ext z)
  rw [header _ _ _ (fun z => p (congrArg Fin.val z)) (fun z => v (congrArg Fin.val z))]
  exact (low ⟨i.val,by omega⟩ i.isLt (fun z => p (congrArg Fin.val z))
    (fun z => v (congrArg Fin.val z))).trans (m.heads i)

theorem clean (m : MarkedState d I f s x u h) (v) (mem : v ∈ x.all) : v.incident = none := by
  cases e : v.incident with
  | none => rfl
  | some i =>
    obtain ⟨_,n,_⟩ := m.body.incident _ mem _ e
    simp [Data.both,m.empty] at n

theorem assemble (m : MarkedState d I f s x u h) (sub : HeapSub h g)
    (inv : Inventory g (attach x L).bodyIds) (files : Files (attach x L) g) :
    Assembled (attach x L) g := by
  have lanes (b) : Lane (attach x L) g b := by
    have c := (m.body.lanes b).extend sub
    exact ⟨c.cells,c.tagged,c.cut,c.chain⟩
  have mem (i) (a : i ∈ h.keys) : i ∈ g.keys := by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp a)
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (sub _ _ lk))
  refine ⟨lanes,files.resident m.body.hull,inv.simple,inv.keys,
    Reown.partition inv lanes files.sites,m.body.hull,m.body.simple,?_,m.body.shortcut,?_,?_⟩
  · intro v n i e
    change v.incident = some i at e
    rw [clean m v n] at e;contradiction
  · intro i r lk j a ptr
    by_cases hit : i ∈ h.keys
    · obtain ⟨q,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hit)
      obtain rfl := Option.some.inj (lk.symm.trans (sub _ _ rd))
      exact (m.body.targets _ _ rd _ _ ptr).imp_left (mem _)
    have key := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    rw [inv.keys,List.mem_toFinset] at key
    rcases List.mem_append.mp key with n|n
    · apply (hit _).elim
      rw [m.body.cover,List.mem_toFinset];exact List.mem_append_left _ n
    obtain ⟨z,l,n⟩ := List.mem_flatMap.mp n
    rw [inv.keys,List.mem_toFinset]
    exact .inl (targets files m.body.hull l n lk ptr)
  intro j a ptr
  by_cases e : j = 4
  · subst j;rw [inv.keys,List.mem_toFinset];exact ref_head (siteAddrs _ false) _ ptr
  by_cases q : j = 5
  · subst j;rw [inv.keys,List.mem_toFinset];exact ref_head (siteAddrs _ true) _ ptr
  rw [header _ _ _ e q] at ptr
  exact mem _ (m.body.heads _ _ ptr)

end Log
end DCH.Unified.Merger.DisjointCoreCreate
