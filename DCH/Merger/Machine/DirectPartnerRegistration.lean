module

public import DCH.Merger.Machine.DisjointRegistration
import Mathlib.Tactic

/-! The same registration code accepts shared and exclusive occurrences
once the equality pass has written the partner field of each packet shell.
Every retained union handle and its old visibility flag is read on heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Discovery
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment Register Creation
open scoped Classical

theorem register_marked {b m : Memory} {I dir l r A B es} (st : Ready b I dir l r A B es)
    (d : Bool) (p : Point) (xs : List Cell) (edit : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (ex : Extends b.heap m.heap) (new_ : ∀a∈xs.map Cell.addr,a∉b.heap.keys)
    (marks : ∀q∈xs,read m.heap q.addr 5=some (ptr ((Partners.partner q.point (cells (!d) A B)).map Cell.addr)))
    (cx : Chain m.heap 1 xs) (arg : m.regs 0=.ptr (locate es p)) (pkt : m.regs 1=head xs) (root : m.regs 9=.ptr dir) :
    let src := oldAt I es (cells (!d) A B)
    ∃ n ids,(disjointProgram d).Runs m n (22*xs.length+13) (m.heap.keys.card+newCount src xs) ∧
      Registered m n d dir (locate es p) xs src ids := by
  let ys := cells (!d) A B
  let src := oldAt I es ys
  let s := saved m dir (locate es p) xs ys
  obtain ⟨header,first,_,_⟩ := inputs st d ex
  obtain ⟨start,finger,par,hdl,data,ks⟩ := save d m root arg pkt header first
  have patch := stash_patch m.heap dir (locate es p) (head xs)
  obtain ⟨off,safe⟩ := dir_apart st d xs new_
  have pre (q : Cell) (hq : q∈xs) : Register.Prepared s.heap d dir q (src q) := by
    have ne : q.addr≠dir := fun eq => off (eq ▸ List.mem_map_of_mem (f:=Cell.addr) hq)
    have same : (src q).map (fun o => o.cell.addr)=(Partners.partner q.point ys).map Cell.addr := by
      simp [src,oldAt,Option.map_map,Function.comp_def]
    refine ⟨same ▸ (unchanged m.heap dir _ _ _ _ (.inl ne)).trans (marks q hq),?_⟩
    intro z hz
    have old := st.old_entry edit gone hq hz
    obtain ⟨_,lk,_⟩ := fetch old.parent
    exact ⟨Entry.copySmall old (fun i f w nf ng rd =>
      (unchanged _ _ _ _ _ _ (.inr ⟨nf,ng⟩)).trans (Extends.read ex rd)),
      fun eq => new_ _ (List.mem_map_of_mem (f:=Cell.addr) hq) (eq ▸ Finmap.mem_of_lookup_eq_some lk)⟩
  have sorted := increasing st.legal edit gone
  have px : (xs.map Cell.point).Nodup := List.pairwise_map.mpr (sorted.imp fun lt eq => lt.ne (congrArg Prod.fst eq))
  obtain ⟨z,ids,reg,out⟩ := Register.run d s dir xs src finger.packet finger.zero par
    (patch.chain cx) (cx.nodup.of_map _) pre (st.separate_packet d xs cx.nodup px new_)
  have restored := restore_run z dir (locate es p) xs out.end_.2.2 (out.patch.outside _ _ _ safe hdl) (out.patch.outside _ _ _ safe data)
  let n := (z.set 0 (.ptr (locate es p))).set 1 (head xs)
  have full := Fragment.join start (Fragment.join reg restored)
  have size : z.heap.keys.card=m.heap.keys.card+newCount src xs := out.size.trans (by rw [ks])
  refine ⟨n,ids,full.weaken (by omega) (by rw [ks,size];simp [src,ys]),out.entries,out.identity,out.distinct,
    fun q hq neq => ks ▸ out.newIds q hq neq,?_,size,by simp [n,Memory.set,Function.update],by simp [n,Memory.set],
    by simpa [n,Memory.set,Function.update] using out.end_.2.2,?_,?_⟩
  · have frame := patch.trans out.patch
    refine ⟨frame.payload,frame.previous,fun i f w off rd => frame.outside i f w ?_ rd⟩
    simp only [List.mem_append,not_or] at off ⊢
    exact ⟨off.1.1,off.2⟩
  · intro i f w _ free scratch rd
    exact out.patch.outside _ _ _ free ((unchanged _ _ _ _ i f scratch).trans rd)
  · intro i f w _ header side_ backlink rd
    exact out.fields _ _ _ side_ backlink ((unchanged _ _ _ _ i f (.inl header)).trans rd)

end DCH.Merger.Physical.SharedHandle.Discovery
