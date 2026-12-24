module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Load

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands SymbolicCreate
open TieBookWrapper (Heap Mem)
open scoped Classical

theorem renew_load (v m g b : Word) :
    loadRegs [(cInGuards,g),(cInMarkers,m),(cInVertices,v),(cInGaps,b)] (fun _ => .nil) =
      renewRegs v m g b := by
  funext i
  by_cases hg : i = cInGuards
  · subst i; simp +decide [loadRegs,renewRegs]
  by_cases hm : i = cInMarkers
  · subst i; simp +decide [loadRegs,renewRegs]
  by_cases hv : i = cInVertices
  · subst i; simp +decide [loadRegs,renewRegs]
  by_cases hb : i = cInGaps
  · subst i; simp +decide [loadRegs,renewRegs]
  simp [loadRegs,renewRegs,hg,hm,hv,hb]

theorem loadSpec (p : Slab.Plan) (r : Fin WorkWidth → Word)
    (old : r (retireSrc 2) = front p.old)
    (last : r (trimSrc 11) = optPtr p.stop)
    (after_ : r (trimSrc 12) = p.after_)
    (post : r (retireSrc 0) = optPtr p.hook.post)
    (pre : r (retireSrc 3) = optPtr p.hook.pre)
    (root : r (retireSrc 9) = .ptr p.hook.root)
    (lane : r (trimSrc 6) = InitLane.first p.vs)
    (d : p.d = renewRegs (r (scanSrc vertexOut)) (r (scanSrc markerOut))
      (r (scanSrc guardOut)) (r (scanSrc gapOut))) :
    loadRegs (updates r) (fun _ => .nil) = p.args := by
  let v := r (scanSrc vertexOut)
  let m := r (scanSrc markerOut)
  let g := r (scanSrc guardOut)
  let b := r (scanSrc gapOut)
  have small : Function.update (Function.update (Function.update
      (fun _ : Fin 16 => Word.nil) 0 (front p.old)) 11 (optPtr p.stop)) 12 p.after_ = p.regs := by
    funext i; fin_cases i <;> simp +decide [Slab.Plan.regs]
  have hook : Function.update (Function.update (Function.update
      (fun _ : Fin 16 => Word.nil) 2 (optPtr p.hook.post)) 3 (optPtr p.hook.pre)) 4 (.ptr p.hook.root) =
        p.hook.regs := by
    funext i; fin_cases i <;> simp +decide [Slab.Hook.regs]
  have blank (n k : ℕ) : (Banks.store (fun _ : Fin n => Word.nil)
      (fun _ : Fin k => Word.nil) ∅).reg = fun _ => .nil := by
    funext i
    exact Fin.addCases (fun j => Banks.left_reg ..) (fun j => Banks.right_reg ..) i
  have seed : (fun _ : Fin Slab.Width => Word.nil) =
      (Banks.store (fun _ : Fin 16 => Word.nil)
        (Banks.store (Banks.store (Banks.store (fun _ : Fin CreateRegs => Word.nil)
          (fun _ : Fin 16 => Word.nil) ∅).reg (Banks.store (fun _ : Fin 16 => Word.nil)
            (fun _ : Fin 16 => Word.nil) ∅).reg ∅).reg (fun _ : Fin 16 => Word.nil) ∅).reg ∅).reg := by
    simp only [blank]
  unfold loadRegs updates routes
  simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,old,last,after_,post,pre,root,lane]
  conv_lhs => rw [seed]
  unfold Slab.Plan.args Slab.inputs Slab.colors Slab.start smallPort hookPort renewPort makePort paintLeft paintRight
  simp only [GuardWindowBridge.Ports.left,GuardWindowBridge.Ports.right,small,hook]
  rw [d]
  have eq := renew_load v m g b
  unfold loadRegs at eq
  simp only [List.foldl_cons,List.foldl_nil] at eq
  dsimp only [v,m,g,b] at eq
  rw [eq]

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
