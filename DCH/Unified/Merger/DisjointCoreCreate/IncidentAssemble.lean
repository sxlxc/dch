module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentFacts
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

open Archive SymbolicCreate Bridge Relabel
namespace Incident

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {p q v : Loc} {vs : List Loc} {o : OwnerRec}
  {w : Word} (a : Links)

variable {ws : Writes} {i u : ℕ} {j : Fin 10} {r : Row}

theorem target (lk : (applyAll h ws).lookup i = some r) (ptr : r j = .ptr u) :
    (∃ v c, (v,c) ∈ ws ∧ u = c) ∨ ∃ q, h.lookup i = some q ∧ q j = .ptr u := by
  induction ws generalizing h with
  | nil => exact .inr ⟨_,lk,ptr⟩
  | cons z ws ih =>
    obtain ⟨v,c⟩ := z
    rcases ih (h:=stamp h v c) lk with ⟨a,b,m,e⟩|⟨q,k,p⟩
    · exact .inl ⟨a,b,.tail _ m,e⟩
    by_cases e : i = v
    · subst i
      have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some k)
      rw [stamp,updField_keys] at m
      obtain ⟨a,d⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
      rw [stamp,updField_lookup_self _ _ d] at k
      obtain rfl := Option.some.inj k.symm
      by_cases n : j = 6
      · rw [n,Function.update_self] at p
        exact .inl ⟨_,_,List.mem_cons_self,Word.ptr.inj p.symm⟩
      rw [Function.update_of_ne n] at p;exact .inr ⟨_,d,p⟩
    rw [stamp,updField_lookup_ne _ _ (by simpa using Ne.symm e)] at k
    exact .inr ⟨_,k,p⟩


def fullLabel (x : Data) := links (batch x.both)

theorem apart (p : Assembled x h) (m : i ∈ x.both.flatMap SiteData.ids) :
    i ∉ x.all.map Loc.addr := by
  have nd := p.unique
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  exact fun n => nd.2.2 _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ n))) _ m rfl

theorem incidence (p : Assembled x h) (s : Log.Files x h)
    (clean : ∀ v ∈ x.all, v.incident = none) (v : Loc) (m : v ∈ x.all)
    (e : (loc (fullLabel x) v).incident = some i) :
    ∃ z ∈ (data (fullLabel x) x).both, i = z.addr ∧
      (z.lo.vertex.addr = v.addr ∨ z.hi.vertex.addr = v.addr ∨ loc (fullLabel x) v ∈ z.inner) := by
  rcases lookup_mem (ws:=batch x.both) (old:=v.incident) (i:=v.addr) e with k|k
  · obtain ⟨z,n,rfl,u,l,eq⟩ := member k
    obtain ⟨d,mem⟩ := Log.group n
    have sub := inside (s.facts _ _ mem) l
    obtain rfl := List.inj_on_of_nodup_map (Relabel.apart p).1 m sub eq
    rw [allSites]
    refine ⟨_,List.mem_map_of_mem n,rfl,?_⟩
    rcases List.mem_cons.mp l with rfl|l
    · exact .inl rfl
    rcases List.mem_cons.mp l with rfl|l
    · exact .inr (.inl rfl)
    exact .inr (.inr (List.mem_map_of_mem (f:=loc _) l))
  rw [clean _ m] at k;contradiction

theorem assemble (p : Assembled x h) (s : Log.Files x h)
    (clean : ∀ v ∈ x.all, v.incident = none) :
    Assembled (data (fullLabel x) x) (applyAll h (batch x.both)) := by
  let y := data (fullLabel x) x
  let g := applyAll h (batch x.both)
  have inv : Inventory g y.bodyIds := Inventory.from_keys (by rw [body,keys,p.cover])
    (by rw [body];exact p.unique)
  have lane (b) : Lane y g b := by
    have l := Relabel.lane (edited s) p b
    exact ⟨l.cells,l.tagged,l.cut,l.chain⟩
  have docs : Log.Files y g := files _ s (fun _ m => (edited s).fixed _ (apart p m))
  have inc : y.hull ⊆ y.all := by rw [everything];exact List.map_subset _ p.hull
  refine ⟨lane,docs.resident inc,inv.simple,inv.keys,Reown.partition inv lane docs.sites,inc,
    (Relabel.hull (fullLabel x) x).symm ▸ p.simple,?_,?_,?_,?_⟩
  · rw [everything]
    intro v m i e
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    exact incidence p s clean u n e
  · rw [everything]
    intro v m i e
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    rw [data,Relabel.cuts];exact p.shortcut u n i e
  · intro i r lk j u ptr
    rw [keys,everything]
    rcases target lk ptr with ⟨v,c,m,rfl⟩|⟨q,k,e⟩
    · rw [p.cover];exact .inl (List.mem_toFinset.mpr (domain s m).2)
    rcases p.targets _ _ k _ _ e with hit|⟨v,m,f,d,r⟩
    · exact .inl hit
    exact .inr ⟨_,List.mem_map_of_mem m,f,d,r⟩
  intro j u e
  rw [header_eq] at e
  rw [keys];exact p.heads _ _ e

/-- The spine keeps the original, vacant incident ports. Owner pointers
and hit records live in the separate index installed by `populate`. -/
def label (_ : Data) := links []

theorem unchanged (x : Data) : data (label x) x = x := by
  have sameLoc : loc (label x) = id := by funext v; rfl
  have sameCut : cut (label x) = id := by funext v; rfl
  have sameLine : line (label x) = id := by
    funext l
    simp [line,sameLoc]
  have sameBound : bound (label x) = id := by
    funext l
    simp [bound,sameLoc,sameLine]
  have sameOwner : owner (label x) = id := by funext o; rfl
  have sameSite : site (label x) = id := by
    funext z
    simp [site,sameLoc,sameBound,sameOwner]
  simp [data,Relabel.data,sameSite,sameLoc,sameCut]

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
