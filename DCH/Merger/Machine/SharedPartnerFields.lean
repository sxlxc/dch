module

public import DCH.Merger.Machine.SharedPartnerWrite
public import DCH.Merger.Machine.DirectPartnerRegistration
public import DCH.Merger.Machine.IndexedState
import Mathlib.Tactic

/-! Blank packet shells receive exactly their opposite occurrence, including
a shared vertex reported by several adjacent contact intervals. Installation
changes no other source field and allocates no records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.ContactPartners
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

def markAll (h : Storage) (pairs : List (Cell×Cell)) :=
  pairs.foldl (fun k ab => setField k ab.1.addr 5 (.ptr ab.2.addr)) h

@[simp] theorem markAll_keys (h : Storage) (pairs : List (Cell×Cell)) : (markAll h pairs).keys=h.keys := by
  induction pairs generalizing h <;> simp_all [markAll,set_keys]

theorem markAll_suffix (h : Storage) (xs ys : List (Cell×Cell)) :
    markAll h (xs++ys)=markAll (markAll h xs) ys := List.foldl_append ..

theorem markAll_frame (h : Storage) (pairs : List (Cell×Cell)) (i : ℕ) (f : Fin 9)
    (off : f≠5 ∨ ∀ ab∈pairs,ab.1.addr≠i) : read (markAll h pairs) i f=read h i f := by
  induction pairs generalizing h with
  | nil => rfl
  | cons ab rest ih =>
    have tail := off.imp_right fun all_ z m => all_ z (.tail _ m)
    exact (ih _ tail).trans (read_set_other _ _ _ _ _ _ (off.elim Or.inr (fun all_ => .inl (all_ ab List.mem_cons_self).symm)))

private theorem markAll_at (h : Storage) (pairs : List (Cell×Cell)) (i : ℕ) (w : Word)
    (live : i∈h.keys) (consistent : ∀ ab∈pairs,ab.1.addr=i → Word.ptr ab.2.addr=w)
    (hit : read h i 5=some w ∨ ∃ ab∈pairs,ab.1.addr=i) : read (markAll h pairs) i 5=some w := by
  induction pairs generalizing h with
  | nil => exact hit.resolve_right (by simp)
  | cons ab rest ih =>
    let k := setField h ab.1.addr 5 (.ptr ab.2.addr)
    apply ih k (by simpa [k,set_keys] using live) (fun e m => consistent e (.tail _ m))
    by_cases eq : ab.1.addr=i
    · left
      have src := consistent ab List.mem_cons_self eq
      change read (setField h _ _ _) _ _=_
      rw [eq,set_read live];simp [src]
    · rcases hit with yes|⟨e,em,ek⟩
      · left;exact (read_set_other _ _ _ _ _ _ (.inl (Ne.symm eq))).trans yes
      · exact .inr ⟨e,(List.mem_cons.mp em).resolve_left (fun e_ => eq (e_ ▸ ek)),ek⟩

theorem marked {v : SpliceView} {T A B : Finset Point} {H K : Finset Shortcut} {src other : List Cell} {rs : List Row}
    (valid : v.Valid T A) (aCuts : ∀k∈H,k.Local (upperClosure B) (upperClosure A))
    (bCuts : ∀k∈K,k.Local (upperClosure A) (upperClosure B))
    (asc : src.map Cell.point=UpperChain A) (bsc : other.map Cell.point=UpperChain B)
    (rows : LocalRows v rs A B H K src other) (h : Storage) (xs : List Cell)
    (packet : xs.map Cell.point=v.fresh) (sub : ∀q∈xs,q∈src) (nd : (src.map Cell.addr).Nodup)
    (blank : ∀q∈xs,read h q.addr 5=some .nil) :
    ∀q∈xs,read (markAll h (jobs v rs)) q.addr 5=some (ptr ((Partners.partner q.point other).map Cell.addr)) := by
  intro q hq
  have ord : Alignment.Increasing other := (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp (bsc ▸ upperChain_increasing B)
  have coords := jobs_exact valid aCuts bCuts asc bsc rows
  have addresses := (List.nodup_map_iff_inj_on nd.of_map).mp nd
  have source := sub q hq
  have mem : q.point∈v.fresh := packet ▸ List.mem_map_of_mem (f:=Cell.point) hq
  obtain ⟨_,lk,_⟩ := fetch (blank q hq)
  have live := Finmap.mem_of_lookup_eq_some lk
  have consistent (ab : Cell×Cell) (m : ab∈jobs v rs) (addr : ab.1.addr=q.addr) :
      Partners.partner q.point other=some ab.2 := by
    obtain ⟨am,bm,_,pt⟩ := (coords ab.1 ab.2).mp m
    have eq := addresses _ am _ source addr
    rw [←eq,pt]
    exact DCH.Merger.Physical.SharedHandle.Creation.partner_eq ord bm
  apply markAll_at _ _ _ _ live
  · intro ab m addr;rw [consistent ab m addr];rfl
  · cases op : Partners.partner q.point other with
    | none => exact .inl (blank q hq)
    | some z =>
      have zm := List.mem_of_find?_eq_some op
      have eq : z.point=q.point := of_decide_eq_true (List.find?_some (p:=fun c : Cell => decide (c.point=q.point)) op)
      exact .inr ⟨(q,z),(coords q z).mpr ⟨source,zm,mem,eq.symm⟩,rfl⟩

end DCH.Merger.Physical.SharedHandle.ContactPartners
