module

public import DCH.Machine.HeapFrameStep
import Mathlib.Tactic

/-! Embedding a callee above an arbitrary pre-existing caller heap gives
an unconditional freshness equation on every instruction. The embedding
remains valid when the local allocator reuses a released address. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.HeapFrame
open scoped Classical

variable {F : ℕ}
def boundary (frame : Rows F) := frame.keys.sup Nat.succ

def shift (frame : Rows F) : Names := ⟨fun a => boundary frame+a,fun _ _ => Nat.add_left_cancel⟩

@[simp] theorem shift_apply (frame : Rows F) (a : ℕ) : shift frame a=boundary frame+a := rfl

theorem below {frame : Rows F} {i : ℕ} (mem : i∈frame.keys) : i<boundary frame := Finset.le_sup (f:=Nat.succ) mem

private theorem high (c : ℕ) (xs : Finset ℕ) : max c ((xs.image (c+·)).sup Nat.succ)=c+xs.sup Nat.succ := by
  induction xs using Finset.induction_on with
  | empty => simp
  | insert a xs _ ih =>
    simp only [Finset.image_insert,Finset.sup_insert]
    change max c (max (c+a+1) ((xs.image (c+·)).sup Nat.succ))=c+max (a+1) (xs.sup Nat.succ)
    omega

variable {M : PointerMachine} {frame : Rows M.fields}

theorem Embeds.fresh {s : M.State} {k : Rows M.fields} (h : Embeds (shift frame) frame s.heap k) :
    shift frame s.fresh=(atHeap (shift frame) s k).fresh := by
  change boundary frame+s.heap.keys.sup Nat.succ=k.keys.sup Nat.succ
  rw [h.keys,Finset.sup_union];exact (high (boundary frame) s.heap.keys).symm

def preload (frame h : Rows F) (a : ℕ) : Option (Fin F→Word) :=
  if a<boundary frame then frame.lookup a else (h.lookup (a-boundary frame)).map (row (shift frame))

theorem preload_live (frame h : Rows F) (i : ℕ) :
    (preload frame h i).isSome ↔ i∈frame.keys∪h.keys.image (shift frame) := by
  by_cases small : i<boundary frame
  · have outside : i∉h.keys.image (shift frame) := by
      rintro v;obtain ⟨x,_,eq⟩ := Finset.mem_image.mp v
      change boundary frame+x=i at eq;omega
    simp [preload,small,outside,Finmap.lookup_isSome,Finmap.mem_keys]
  · have no : i∉frame.keys := fun h => small (below h)
    have yes : i∈h.keys.image (shift frame) ↔ i-boundary frame∈h.keys := by
      constructor
      · intro hi;obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi;simpa using ha
      · intro hi;refine Finset.mem_image.mpr ⟨_,hi,?_⟩;change boundary frame+(i-boundary frame)=i;omega
    simp [preload,small,no,yes,Finmap.lookup_isSome,Finmap.mem_keys]

def place (frame h : Rows F) : Rows F :=
  Finmap.keysLookupEquiv.symm ⟨⟨frame.keys∪h.keys.image (shift frame),preload frame h⟩,preload_live frame h⟩

theorem embed_place (frame h : Rows F) : Embeds (shift frame) frame h (place frame h) := by
  constructor
  · simp [place]
  · intro i _ hr;have lt := below hr;change boundary frame+i<boundary frame at lt;omega
  · intro i r hi
    have sub : boundary frame+i-boundary frame=i := by omega
    simp [place,preload]
    exact ⟨r,(congrArg (fun k => h.lookup k) sub).trans hi,rfl⟩
  · intro i r hi
    have lt := below (show i∈frame.keys from Finmap.mem_of_lookup_eq_some hi)
    simp [place,preload,lt,hi]

theorem Embeds.determined {f : Names} {frame h k k' : Rows F} (a : Embeds f frame h k) (b : Embeds f frame h k') : k=k' := by
  apply Finmap.ext_lookup;intro i
  by_cases mem : i∈frame.keys
  · obtain ⟨r,hr⟩ := Finmap.mem_iff.mp mem;exact (a.callerRow _ _ hr).trans (b.callerRow _ _ hr).symm
  · by_cases local_ : i∈h.keys.image f
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp local_
      obtain ⟨r,hr⟩ := Finmap.mem_iff.mp hj;exact (a.localRow _ _ hr).trans (b.localRow _ _ hr).symm
    · have na : i∉k := by change i∉k.keys;rw [a.keys];simp [mem,local_]
      have nb : i∉k' := by change i∉k'.keys;rw [b.keys];simp [mem,local_]
      rw [Finmap.lookup_eq_none.mpr na,Finmap.lookup_eq_none.mpr nb]

def placeState (frame : Rows M.fields) (s : M.State) : M.State := atHeap (shift frame) s (place frame s.heap)

theorem place_step (frame : Rows M.fields) {s t : M.State} (run : M.step s=some t) :
    M.step (placeState frame s)=some (placeState frame t) := by
  obtain ⟨k,step,sh⟩ := one run (embed_place frame s.heap) (fun _ _ _ => (embed_place frame s.heap).fresh)
  rw [sh.determined (embed_place frame t.heap)] at step
  exact step

theorem place_size (frame : Rows F) (h : Rows F) : (place frame h).keys.card=h.keys.card+frame.keys.card := (embed_place frame h).card

end DCH.PointerMachine.HeapFrame
