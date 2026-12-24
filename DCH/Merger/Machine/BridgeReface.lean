module

public import DCH.Merger.Machine.BridgeFindPublish

/-! Renew the source-facing pointers of a surviving bridge whose
equality changed. Its contacts already occupy the third fields of the
two permanent slots. Four writes refresh both descriptors and preserve
the stored contacts and the equality-index fields. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def Data.reface (x : Data) (h : Storage) (i : ℕ) := setField (setField h i 0 (.ptr x.facing.addr)) i 1 (.ptr x.other.addr)

theorem Data.reface_keys (r : Data) (h : Storage) (i : ℕ) : (r.reface h i).keys=h.keys := by simp [reface,set_keys]

theorem Data.reface_frame (r : Data) {h : Storage} {i j : ℕ} {f : Fin 9} (live : i∈h.keys)
    (outside : j≠i ∨ (f≠0 ∧ f≠1)) : read (r.reface h i) j f=read h j f := by
  have mid : i∈(setField h i 0 (.ptr r.facing.addr)).keys := by rwa [set_keys]
  rcases outside with ne|⟨n0,n1⟩
  · simp [reface,set_read mid,set_read live,ne]
  · simp [reface,set_read mid,set_read live,n0,n1]

theorem Data.reface_hit (r : Data) {h : Storage} {i : ℕ} (live : i∈h.keys)
    (contact : read h i 2=some (.ptr r.contact.addr)) : (r.atRow i).Stored (r.reface h i) := by
  have mid : i∈(setField h i 0 (.ptr r.facing.addr)).keys := by rwa [set_keys]
  constructor <;> simp [reface,Data.atRow,set_read mid,set_read live,contact]

def write2 (dst a b : Reg) : Code := .seq (putField dst 0 a) (putField dst 1 b)

theorem write_two (s : Mem) (dst a b : Reg) (i : ℕ) (r : Data) (target : s.reg dst=.ptr i) (live : i∈s.heap.keys)
    (one : s.reg a=.ptr r.facing.addr) (two : s.reg b=.ptr r.other.addr) :
    (write2 dst a b).exec s=some {s with heap:=r.reface s.heap i} := by
  let u : Mem := {s with heap:=setField s.heap i 0 (s.reg a)}
  have first : (putField dst 0 a).exec s=some u := putField_exec target live
  have second := putField_exec (s:=u) (b:=dst) (f:=1) (v:=b) target (by simpa [u,set_keys] using live)
  simp only [write2,Script.exec,first,Option.bind_some,second];simp [Data.reface,u,one,two]

def renewSlots : Code := .seq (load 34 7 32) <| .seq (load 35 7 33) <|
  .seq (load 33 3 33) <| .seq (write2 32 0 1) (write2 33 1 0)

theorem renew_slots (s : Mem) (a b x y : Cell) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (la : s.reg 34=.ptr (loc x.point)) (lb : s.reg 35=.ptr (loc y.point))
    (fa : s.reg 0=.ptr a.addr) (fb : s.reg 1=.ptr b.addr)
    (sx : Room s.heap loc room x.point) (sy : Room s.heap loc room y.point)
    (apart : room x.point true≠room y.point false)
    (left : read s.heap (room x.point true) 2=some (.ptr y.addr))
    (right : read s.heap (room y.point false) 2=some (.ptr x.addr)) :
    let out : Data := ⟨a,b,y⟩
    let inc : Data := ⟨b,a,x⟩
    ∃ t,renewSlots.exec s=some t ∧ t.heap=inc.reface (out.reface s.heap (room x.point true)) (room y.point false) ∧
      (out.atRow (room x.point true)).Stored t.heap ∧ (inc.atRow (room y.point false)).Stored t.heap ∧
      ∀ k,k≠32 → k≠33 → t.reg k=s.reg k := by
  let out : Data := ⟨a,b,y⟩
  let inc : Data := ⟨b,a,x⟩
  let u := s.put 32 (.ptr (room x.point true))
  let v := u.put 33 (.ptr (room y.point true))
  let w := v.put 33 (.ptr (room y.point false))
  let v1 : Mem := {w with heap:=out.reface s.heap (room x.point true)}
  let t : Mem := {v1 with heap:=inc.reface v1.heap (room y.point false)}
  have l : (load 34 7 32 : Code).exec s=some u := read_exec la sx.first
  have r : (load 35 7 33 : Code).exec u=some v := read_exec lb sy.first
  have next : (load 33 3 33 : Code).exec v=some w := read_exec rfl sy.second
  have rwL : (write2 32 0 1).exec w=some v1 := write_two w _ _ _ _ out rfl (sx.resident true) fa fb
  have live : room y.point false∈v1.heap.keys := by simpa [v1,Data.reface_keys] using sy.resident false
  have rwR : (write2 33 1 0).exec v1=some t := write_two v1 _ _ _ _ inc rfl live fb fa
  have hit := out.reface_hit (sx.resident true) left
  exact ⟨t,by simp only [renewSlots,Script.exec,l,r,next,rwL,rwR,Option.bind_some],rfl,
    ⟨(inc.reface_frame live (.inl apart)).trans hit.edit,(inc.reface_frame live (.inl apart)).trans hit.keep,
      (inc.reface_frame live (.inl apart)).trans hit.target⟩,
    inc.reface_hit live ((out.reface_frame (sx.resident true) (.inl apart.symm)).trans right),
    fun k n m => (Function.update_of_ne m _ _).trans ((Function.update_of_ne m _ _).trans (Function.update_of_ne n _ _))⟩

end DCH.Merger.Physical.BridgeCode.Capture
