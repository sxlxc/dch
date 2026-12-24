module

public import DCH.Hull.ChartSlotCompanionLayoutChange
import Mathlib.Tactic

/-! Adding a companion and updating any of the original seven low fields. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

def paired (h : Rows 9) (z i b : ℕ) (v : Fields) (w : Word) :=
  (h.insert i (mask v z b)).insert b (highPart v i w)

theorem Layout.pair (ok : Layout H h z w xs) (rd : H.lookup i=some v)
    (off : i∉xs.map Prod.fst) (free : b∉h) :
    Layout H (paired h z i b v w) z (.ptr b) ((i,b)::xs) := by
  let k := paired h z i b v w
  have sub : h.keys⊆k.keys := fun _ h =>
    Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr h)))
  have here : i∈H := Finmap.mem_of_lookup_eq_some rd
  have miss : b∉H := fun hit => free (ok.sub hit)
  have outer (j a) (mem : (j,a)∈xs) : k.lookup a=h.lookup a := by
    obtain ⟨_,m,x⟩ := ok.apart _ _ mem
    have ne : a≠b := fun e => free (e ▸ m)
    have diff : a≠i := fun e => x (e.symm ▸ here)
    exact (Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert_of_ne _ diff)
  refine ⟨sub ok.tag,ok.away,.cons (Finmap.lookup_insert _) rfl (ok.stack.same ?_),
    List.nodup_cons.mpr ⟨off,ok.unique⟩,?_,?_⟩
  · intro j a mem r read
    exact ⟨r,(outer _ _ mem).trans read,rfl,rfl⟩
  · intro j a mem
    rcases List.mem_cons.mp mem with eq|mem
    · cases eq;exact ⟨here,Finmap.mem_insert.mpr (.inl rfl),miss⟩
    obtain ⟨m,n,x⟩ := ok.apart _ _ mem
    exact ⟨m,sub n,x⟩
  intro j u read
  have ne : j≠b := fun e => miss (e ▸ Finmap.mem_of_lookup_eq_some read)
  by_cases eq : j=i
  · subst j
    obtain rfl := Option.some.inj (read.symm.trans rd)
    exact .split ((Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _))
      (Finmap.lookup_insert _) List.mem_cons_self
  exact (ok.at_ _ _ read).same (fun a => by simp [eq])
    ((Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert_of_ne _ eq))
    (fun a => outer j a)

variable {f : Fin 11}

theorem Layout.update_body (ok : Layout H h z w xs) (rd : H.lookup i=some v)
    (read : h.lookup i=some r) (gate : f.val<7) :
    let m := h.insert i (Function.update r (⟨f.val,by omega⟩ : Fin 9) t)
    Layout (H.insert i (Function.update v f t)) m z w xs := by
  dsimp only
  have in_ := Finmap.mem_of_lookup_eq_some rd
  have held (j a) (mem : (j,a)∈xs) : a≠i :=
    fun e => (ok.apart _ _ mem).2.2 (e.symm ▸ in_)
  refine ok.update in_ ?_ (fun _ m => Finmap.mem_insert.mpr (.inr m))
    (fun _ _ n => Finmap.lookup_insert_of_ne _ n)
    (fun _ _ m _ => Finmap.lookup_insert_of_ne _ (held _ _ m))
    (fun _ m _ read => ⟨_,(Finmap.lookup_insert_of_ne _ (held _ _ m)).trans read,rfl,rfl⟩)
  let a : Fin 9 := ⟨f.val,by omega⟩
  have same (j : Fin 11) (ge : 7≤j.val) : Function.update v f t j=v j :=
    Function.update_of_ne (by omega) ..
  have fields : low (Function.update v f t)=Function.update (low v) a t := by
    funext j
    by_cases eq : j=a
    · subst j;rw [Function.update_self];exact Function.update_self f t v
    rw [Function.update_of_ne eq]
    exact Function.update_of_ne (show Fin.castAdd 2 j ≠ f from fun e => eq (Fin.ext (show j.val=f.val from congrArg Fin.val e))) _ v
  cases ok.at_ _ _ rd with
  | plain raw clean nil_ off =>
    obtain rfl := Option.some.inj (raw.symm.trans read)
    exact .plain (by rw [fields];exact Finmap.lookup_insert _)
      (by rw [same 7 (by decide)];exact clean)
      (by rw [same 9 (by decide),same 10 (by decide)];exact nil_) off
  | @split b next raw other pair =>
    obtain rfl := Option.some.inj (raw.symm.trans read)
    refine .split (b:=b) (w:=next) ?_ ?_ pair
    · have full : mask (Function.update v f t) z b=Function.update (mask v z b) a t := by
        have n7 : a≠7 := by intro e;have : f.val=7 := congrArg Fin.val e;omega
        have n8 : a≠8 := by intro e;have : f.val=8 := congrArg Fin.val e;omega
        rw [mask,mask,fields,Function.update_comm n7,Function.update_comm n8]
      rw [full];exact Finmap.lookup_insert _
    rw [Finmap.lookup_insert_of_ne _ (held _ _ pair),other]
    simp only [highPart,same 7 (by decide),same 8 (by decide),same 9 (by decide),same 10 (by decide)]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
