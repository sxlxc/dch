module

public import DCH.Merger.Machine.PhysicalChain
public import DCH.FingerTree.Link
import Mathlib.Tactic

/-! Decode the exact public calling convention into physical input
chains, retaining all caller-owned base addresses, including reused
ones. No stack threads, geometry, or helper records are preinstalled. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical
open PointerMachine FingerTree.Code

abbrev standard {N : ℕ} (code : Link.Bytecode N) (entry : Fin N) : Program where
  machine := withCode code
  createLabel := entry
  replaceLeft := entry
  replaceRight := entry
  port := ⟨(fun i => (⟨i.val,by omega⟩ : Fin 10)),fun _ _ e => Fin.ext (congrArg (Fin.val (n:=10)) e)⟩
  field := ⟨(fun i => (⟨i.val,by omega⟩ : Fin 9)),fun _ _ e => Fin.ext (congrArg (Fin.val (n:=9)) e)⟩

def Extends (h k : Storage) := ∀ i row, h.lookup i=some row → k.lookup i=some row

theorem Extends.refl (h : Storage) : Extends h h := fun _ _ lk => lk

theorem Extends.trans {h k z : Storage} (a : Extends h k) (b : Extends k z) : Extends h z :=
  fun i row lk => b i row (a i row lk)

theorem Extends.keys {h k : Storage} (e : Extends h k) : h.keys ⊆ k.keys := by
  intro i hi
  obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi))
  exact Finmap.mem_of_lookup_eq_some (e i r lk)

theorem Extends.insert (h : Storage) (i : ℕ) (r : Fin 9 → Word) (fresh : i ∉ h.keys) : Extends h (h.insert i r) := by
  intro j row lk
  have ne : j ≠ i := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some lk)
  simpa [Finmap.lookup_insert_of_ne,ne] using lk

theorem Extends.chain {h k : Storage} (e : Extends h k) {f xs} (s : Chain h f xs) : Chain k f xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨r,lk,base,next,⟨b,lb,bx,by'⟩,tail⟩ := s
    exact ⟨r,e _ _ lk,base,next,⟨b,e _ _ lb,bx,by'⟩,ih tail⟩

theorem Chain.live {h : Storage} {f xs} (s : Chain h f xs) : ∀ i ∈ xs.map Cell.addr, i ∈ h.keys := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨r,lk,_,_,_,rest⟩ := s
    intro i mem
    exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ Finmap.mem_of_lookup_eq_some lk) (ih rest i)

variable {N : ℕ} {code : Link.Bytecode N} {entry : Fin N}
local notation "P" => standard code entry

@[simp] theorem pair_zero (a b : Word) : ((P).pair a b) 0=a := by
  change Function.update (Function.update (fun _ : Fin 9 => Word.nil) 0 a) 1 b 0 = a
  simp [Function.update]

@[simp] theorem pair_one (a b : Word) : ((P).pair a b) 1=b := by
  change Function.update (Function.update (fun _ : Fin 9 => Word.nil) 0 a) 1 b 1 = b
  simp

theorem pair_spare (a b : Word) (f : Fin 9) (x : f≠0) (y : f≠1) : ((P).pair a b) f=.nil := by
  change Function.update (Function.update (fun _ : Fin 9 => Word.nil) 0 a) 1 b f = _
  simp [Function.update,x,y]

structure Decoded (s : (P).machine.State) (pk : Packet P) (L : List Point) (xs : List Cell) : Prop where
  chain : Chain pk.state.heap 1 xs
  head_eq : head xs=pk.head
  values : xs.map Cell.point=L
  bases : xs.map (fun c => (c.point,c.base))=pk.bases
  distinct : (xs.map Cell.addr).Nodup
  fresh : ∀ i ∈ xs.map Cell.addr, i ∉ s.heap.keys
  old : Extends s.heap pk.state.heap
  registers : pk.state.reg=s.reg
  size : pk.state.heap.keys.card ≤ s.heap.keys.card+2*L.length
  spare : ∀ q∈xs, ∀ f : Fin 9, f≠0 → f≠1 → FingerTree.Code.read pk.state.heap q.addr f=some .nil
  cover : ∀ i∈pk.state.heap.keys, i∈s.heap.keys ∨ i∈xs.map Cell.addr ∨ i∈xs.map Cell.base

private theorem decode_cons (s t : (P).machine.State) (L : List Point) (p : Point) (tail : Packet P) (xs : List Cell)
    (d : Decoded s tail L xs) (base : ℕ) (live : ∃ row, t.heap.lookup base=some row ∧
      row 0=.scalar p.1 ∧ row 1=.scalar p.2) (ext : Extends tail.state.heap t.heap)
    (regs : t.reg=tail.state.reg) (size : t.heap.keys.card ≤ tail.state.heap.keys.card+1)
    (more : ∀ i∈t.heap.keys, i∈tail.state.heap.keys ∨ i=base) :
    let new_ := (P).allocPair t (.ptr base) tail.head
    let pk : Packet P := ⟨new_.1,new_.2,(p,base)::tail.bases⟩
    Decoded s pk (p::L) (⟨t.fresh,base,p⟩::xs) := by
  let r := (P).pair (.ptr base) tail.head
  have fresh := PointerMachine.fresh_not_mem t
  have added := Extends.insert t.heap t.fresh r fresh
  have all_ := d.old.trans ext
  have prior := ext.chain d.chain
  refine ⟨⟨r,by simp [Program.allocPair,r],by simp [r],?_,?_,added.chain prior⟩,
    rfl,by simp [d.values],by simp [d.bases],List.nodup_cons.mpr ⟨fun h => fresh (prior.live _ h),d.distinct⟩,
    ?_,all_.trans added,regs.trans d.registers,?_,?_,?_⟩
  · simpa [r] using d.head_eq.symm
  · obtain ⟨b,lk,bx,by'⟩ := live
    exact ⟨b,added _ b lk,bx,by'⟩
  · intro i hi
    exact (List.mem_cons.mp hi).elim (fun eq h => fresh (all_.keys (show t.fresh ∈ s.heap.keys from (show i=t.fresh from eq) ▸ h))) (d.fresh i)
  · simp only [Program.allocPair,insertKeys,Finset.card_insert_of_notMem fresh,List.length_cons]
    have := d.size
    omega
  · intro q hq f x y
    rcases List.mem_cons.mp hq with rfl|hq
    · simp [Program.allocPair,FingerTree.Code.read,pair_spare _ _ _ x y]
    · obtain ⟨b,lk,v⟩ := fetch (d.spare q hq f x y)
      have stored := added q.addr b (ext q.addr b lk)
      change FingerTree.Code.read (t.heap.insert t.fresh r) q.addr f=some .nil
      simp [FingerTree.Code.read,stored,v]
  · intro i hi
    change i∈(t.heap.insert t.fresh r).keys at hi
    rw [insertKeys] at hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact .inr (.inl List.mem_cons_self)
    · rcases more i hi with prior|rfl
      · exact (d.cover i prior).imp_right (fun v => v.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
      · exact .inr (.inr List.mem_cons_self)

/-- Both payload words and every physical next pointer come from the public
packet constructor. The caller may share a base with an earlier operand. -/
theorem decode_packet (s : (P).machine.State) (reuse : Point → Option ℕ) (L : List Point)
    (valid : ∀ p ∈ L, ∀ i, reuse p=some i → ∃ row, s.heap.lookup i=some row ∧
      row 0=.scalar p.1 ∧ row 1=.scalar p.2) :
    ∃ xs, Decoded s ((P).marshalUsing s reuse L) L xs := by
  induction L with
  | nil => exact ⟨[],⟨trivial,rfl,rfl,rfl,.nil,by simp,.refl _,rfl,by simp [Program.marshalUsing],by simp,fun _ h => .inl h⟩⟩
  | cons p L ih =>
    obtain ⟨xs,d⟩ := ih (fun q h => valid q (.tail _ h))
    let tail := (P).marshalUsing s reuse L
    cases h : reuse p with
    | some base =>
      obtain ⟨row,lk,rx,ry⟩ := valid p List.mem_cons_self base h
      have dec := decode_cons s tail.state L p tail xs d base ⟨row,d.old _ row lk,rx,ry⟩ (.refl _) rfl (by omega) (fun _ h => .inl h)
      exact ⟨_,by simpa [Program.marshalUsing,h,tail] using dec⟩
    | none =>
      let after := ((P).allocPair tail.state (.scalar p.1) (.scalar p.2)).1
      let row := (P).pair (.scalar p.1) (.scalar p.2)
      have fr := PointerMachine.fresh_not_mem tail.state
      have ex : Extends tail.state.heap after.heap := Extends.insert _ _ row fr
      have dec := decode_cons s after L p tail xs d tail.state.fresh
        ⟨row,by simp [after,Program.allocPair,row],by simp [row],
          by simp [row]⟩ ex rfl
        (by simp [after,Program.allocPair,insertKeys,Finset.card_insert_of_notMem fr])
        (by intro i hi;simpa [after,Program.allocPair,insertKeys,or_comm] using hi)
      exact ⟨_,by simpa [Program.marshalUsing,h,tail,after] using dec⟩

end DCH.Merger.Physical
